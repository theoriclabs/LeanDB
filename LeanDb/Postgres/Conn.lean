import Std.Data.HashMap
import LeanDb.Transaction.Core
import LeanDb.Postgres.Error
import LeanDb.Postgres.Crypto
import LeanDb.Postgres.Tls
import LeanDb.Postgres.Wire
import LeanDb.Postgres.Value

namespace LeanDb.Postgres

/-! # PostgreSQL connection, query execution, transactions, and notifications

Provides `Conn`, `PgM`, `QueryResult`, startup & authentication (`Ok`,
`Cleartext`, `MD5`, `SCRAM-SHA-256`), Simple & Extended Query execution,
shared `runTxWith` transactions (`transaction`, `withTransaction`,
`readOnlyTransaction`, `withReadOnlyTransaction`, `withSavepoint`), and
asynchronous notification handling (`drainNotifications`, `waitNotification`,
`waitNotificationTimeout`).
-/

/-- Result of executing a PostgreSQL simple or extended query. -/
structure QueryResult where
  fields : Array FieldDesc := #[]
  rows : Array PgRow := #[]
  commandTag : String := ""
  rowsAffected : Nat := 0
  deriving Repr

/-- An active PostgreSQL client connection. Not thread-safe for concurrent use
    by multiple tasks simultaneously; use `Pool` for concurrent access. -/
structure Conn where
  wire : WireConn
  backendPid : Int32
  serverParams : IO.Ref (Std.HashMap String String)
  txStatus : IO.Ref TxStatus
  txDepth : IO.Ref Nat
  poisoned : IO.Ref (Option String)
  broken : IO.Ref Bool
  closed : IO.Ref Bool
  notifications : IO.Ref (Array PgNotification)

/-- The PostgreSQL monad: a connection, typed `PgError`, and `IO`. -/
abbrev PgM := ReaderT Conn (ExceptT PgError IO)

def PgM.run (conn : Conn) (act : PgM α) : IO (Except PgError α) :=
  (act conn).run

-- ============================================================================
-- Connection health & lifecycle
-- ============================================================================

def Conn.poison (conn : Conn) (why : String) : IO Unit :=
  conn.poisoned.set (some why)

def Conn.isPoisoned (conn : Conn) : IO Bool :=
  return (← conn.poisoned.get).isSome

def Conn.markBroken (conn : Conn) : IO Unit :=
  conn.broken.set true

def Conn.isClosed (conn : Conn) : IO Bool :=
  conn.closed.get

def Conn.getTxStatus (conn : Conn) : IO TxStatus :=
  conn.txStatus.get

def Conn.getTxDepth (conn : Conn) : IO Nat :=
  conn.txDepth.get

def Conn.serverParam? (conn : Conn) (name : String) : IO (Option String) :=
  return (← conn.serverParams.get).get? name

/-- True when the connection is open, unpoisoned, unbroken, outside any
    transaction, and PostgreSQL reports `ReadyForQuery ('I')`. -/
def Conn.isHealthy (conn : Conn) : IO Bool := do
  if ← conn.closed.get then return false
  if ← conn.broken.get then return false
  if (← conn.poisoned.get).isSome then return false
  if (← conn.txDepth.get) != 0 then return false
  if (← conn.txStatus.get) != .idle then return false
  return true

/-- Close the connection cleanly (sending `Terminate 'X'` best-effort). Idempotent. -/
def Conn.close (conn : Conn) : IO Unit := do
  let already ← conn.closed.modifyGet fun c => (c, true)
  if !already then
    try conn.wire.transport.cancelRecv catch _ => pure ()
    try
      unless ← conn.broken.get do
        let _ ← conn.wire.send encodeTerminate
        pure ()
    catch _ => pure ()
    try conn.wire.transport.close catch _ => pure ()

-- ============================================================================
-- Startup & authentication handshake
-- ============================================================================

private inductive ScramPhase where
  | awaitContinue (st : Crypto.ScramClientState)
  | awaitFinal (st : Crypto.ScramFinalState)
  | verified

private def escapeOptionValue (value : String) : String :=
  value.foldl (init := "") fun acc c =>
    (if c.isWhitespace || c == '\\' then acc.push '\\' else acc).push c

/-- Startup parameters sent in the v3 `StartupMessage`. Public for offline tests;
    `search_path` and `default_transaction_read_only` travel inside `options`
    (backslash-escaped), so values can never split into extra `-c` switches. -/
def buildStartupParams (cfg : ConnConfig) : List (String × String) := Id.run do
  let mut base : List (String × String) := [
    ("user", cfg.user),
    ("database", cfg.database),
    ("client_encoding", "UTF8"),
    ("application_name", cfg.applicationName)
  ]
  let mut existingOpts : Option String := none
  let mut rest : List (String × String) := []
  for (k, v) in cfg.extraParams do
    if k == "options" then
      existingOpts := match existingOpts with
        | none => some v
        | some prev => some s!"{prev} {v}"
    else if k != "user" && k != "database" && k != "client_encoding" && k != "application_name" then
      rest := rest ++ [(k, v)]
  let searchPath : Option String :=
    match cfg.schemaSearchPath? with
    | .ok (some sp) => some sp
    | _ => cfg.searchPath
  if cfg.readOnly then
    existingOpts := match existingOpts with
      | none => some "-c default_transaction_read_only=on"
      | some prev => some s!"{prev} -c default_transaction_read_only=on"
  let finalOpts : Option String :=
    match existingOpts, searchPath.map escapeOptionValue with
    | none, none => none
    | some o, none => some o
    | none, some sp => some s!"-c search_path={sp}"
    | some o, some sp => some s!"{o} -c search_path={sp}"
  if let some opts := finalOpts then
    base := base ++ [("options", opts)]
  return base ++ rest

private def waitBefore (transport : Transport) (deadline : Nat) : IO (Except PgError Bool) := do
  let now ← IO.monoMsNow
  if now ≥ deadline then return .ok false
  transport.waitReadableTimeout (deadline - now)

private def connectionDeadline (cfg : ConnConfig) : IO (Option Nat) := do
  if cfg.connectTimeoutMs == 0 then return none
  return some ((← IO.monoMsNow) + cfg.connectTimeoutMs)

private def connectWithDeadline (cfg : ConnConfig) (transport : Transport) (deadline : Option Nat) :
    IO (Except PgError Conn) := do
  if let .error e := cfg.validate then return .error e
  let wire ← WireConn.new transport cfg.maxMessageBytes
  let params := buildStartupParams cfg
  if cfg.password.contains '\x00' ||
      params.any (fun (key, value) => key.isEmpty || key.contains '\x00' || value.contains '\x00') then
    return .error (.config "startup parameters must have nonempty keys and contain no NUL bytes")
  match ← wire.send (encodeStartup params) with
  | .error e => return .error e
  | .ok () => pure ()
  let mut serverParams : Std.HashMap String String := {}
  let mut backendPid : Int32 := 0
  let mut notifications : Array PgNotification := #[]
  let mut scramPhase : Option ScramPhase := none
  let mut sentPassword := false
  let mut authenticated := false
  let mut ready := false
  while !ready do
    let wait := deadline.map (waitBefore transport) |>.getD (pure (.ok true))
    let msg ← match ← wire.readMessageWith wait with
      | .ok (some m) => pure m
      | .ok none =>
          let now ← IO.monoMsNow
          if deadline.any (fun endAt => decide (endAt ≤ now)) then
            let phase :=
              if authenticated then "waiting for ReadyForQuery"
              else match scramPhase with
                | some (.awaitContinue _) => "waiting for the SCRAM challenge"
                | some (.awaitFinal _) => "verifying the SCRAM proof"
                | some .verified => "waiting for AuthenticationOk"
                | none => "waiting for authentication"
            return .error (.transport s!"PostgreSQL connection deadline expired while {phase}")
          return .error (.transport "PostgreSQL startup transport stopped before authentication completed")
      | .error e => return .error e
    match msg with
    | .auth .ok =>
        if authenticated then
          return .error (.protocol "duplicate AuthenticationOk")
        match scramPhase with
        | some (.awaitContinue _) | some (.awaitFinal _) =>
            return .error (.auth "server skipped SCRAM-SHA-256 final verification")
        | _ => authenticated := true
    | .auth .cleartext =>
        if authenticated || sentPassword || scramPhase.isSome then
          return .error (.protocol "unexpected cleartext password request")
        unless cfg.allowCleartextPassword do
          return .error (.auth "server requested a cleartext password; this must be explicitly enabled")
        sentPassword := true
        match ← wire.send (encodePasswordMessage cfg.password) with
        | .ok () => pure ()
        | .error e => return .error e
    | .auth (.md5 salt) =>
        if authenticated || sentPassword || scramPhase.isSome then
          return .error (.protocol "unexpected MD5 password request")
        sentPassword := true
        let digest := Crypto.pgMd5Password cfg.user cfg.password salt
        match ← wire.send (encodePasswordMessage digest) with
        | .ok () => pure ()
        | .error e => return .error e
    | .auth (.sasl mechs) =>
        if authenticated || sentPassword || scramPhase.isSome then
          return .error (.protocol "unexpected AuthenticationSASL during startup")
        if !mechs.contains "SCRAM-SHA-256" then
          return .error (.auth s!"server offered unsupported SASL mechanisms: {mechs.toList}")
        let nonce ← Crypto.generateScramNonce
        let (st, clientFirst) := Crypto.scramClientFirst cfg.user cfg.password nonce
        scramPhase := some (.awaitContinue st)
        match ← wire.send (encodeSaslInitialResponse "SCRAM-SHA-256" clientFirst.toUTF8) with
        | .ok () => pure ()
        | .error e => return .error e
    | .auth (.saslContinue data) =>
        let some (.awaitContinue st) := scramPhase
          | return .error (.protocol "unexpected AuthenticationSASLContinue during startup")
        let some serverFirst := String.fromUTF8? data
          | return .error (.protocol "invalid UTF-8 in SCRAM server-first-message")
        match Crypto.scramClientFinal st serverFirst with
        | .error err => return .error (.auth err)
        | .ok (finalSt, clientFinal) =>
            scramPhase := some (.awaitFinal finalSt)
            match ← wire.send (encodeSaslResponse clientFinal.toUTF8) with
            | .ok () => pure ()
            | .error e => return .error e
    | .auth (.saslFinal data) =>
        let some (.awaitFinal finalSt) := scramPhase
          | return .error (.protocol "unexpected AuthenticationSASLFinal during startup")
        let some serverFinal := String.fromUTF8? data
          | return .error (.protocol "invalid UTF-8 in SCRAM server-final-message")
        match Crypto.scramVerifyServerFinal finalSt serverFinal with
        | .error err => return .error (.auth err)
        | .ok () => scramPhase := some .verified
    | .auth (.unsupported code) =>
        return .error (.auth s!"unsupported PostgreSQL authentication type: {code}")
    | .parameterStatus k v =>
        serverParams := serverParams.insert k v
    | .backendKeyData pid _ =>
        backendPid := pid
    | .noticeResponse _ =>
        pure ()
    | .notificationResponse n =>
        notifications := notifications.push n
    | .errorResponse fields =>
        if fields.isAuthFailure then
          return .error (.auth fields.render (some fields))
        else
          return .error (.server fields)
    | .readyForQuery status =>
        if !authenticated || status != .idle then
          return .error (.protocol "unexpected ReadyForQuery before idle authenticated startup")
        ready := true
    | other =>
        return .error (.protocol s!"unexpected message during startup: {repr other}")
  let paramsRef ← IO.mkRef serverParams
  let txStatusRef ← IO.mkRef .idle
  let txDepthRef ← IO.mkRef (0 : Nat)
  let poisonedRef ← IO.mkRef none
  let brokenRef ← IO.mkRef false
  let closedRef ← IO.mkRef false
  let notifsRef ← IO.mkRef notifications
  return .ok {
    wire
    backendPid
    serverParams := paramsRef
    txStatus := txStatusRef
    txDepth := txDepthRef
    poisoned := poisonedRef
    broken := brokenRef
    closed := closedRef
    notifications := notifsRef
  }

/-- Startup-only simple query used to bind a schema before the `Conn` API exists. -/
private def startupQueryText (conn : Conn) (sql : String) : IO (Except PgError (Option String)) := do
  match ← conn.wire.send (encodeQuery sql) with
  | .error e => return .error e
  | .ok () => pure ()
  let mut value : Option String := none
  let mut err : Option PgError := none
  repeat
    match ← conn.wire.readMessage with
    | .error e => return .error e
    | .ok (.dataRow cols) =>
        if let some (some raw) := cols[0]? then
          value := String.fromUTF8? raw
    | .ok (.errorResponse f) => err := some (.server f)
    | .ok (.readyForQuery st) =>
        conn.txStatus.set st
        break
    | .ok (.parameterStatus k v) => conn.serverParams.modify (·.insert k v)
    | .ok (.notificationResponse n) => conn.notifications.modify (·.push n)
    | .ok _ => pure ()
  match err with
  | some e => return .error e
  | none => return .ok value

/-- After startup, make sure a schema-bound session really resolves to its schema:
    `search_path` silently skips missing schemas, which would otherwise route
    migrations and metadata into `public`. Creates the schema when allowed. -/
def bindSessionSchema (cfg : ConnConfig) (conn : Conn) : IO (Except PgError Unit) := do
  let some schema := cfg.schema | return .ok ()
  let quoted ← match quoteIdentChecked "schema" schema with
    | .ok q => pure q
    | .error e => return .error e
  let current ← match ← startupQueryText conn "SELECT pg_catalog.current_schema()::text" with
    | .ok v => pure v
    | .error e => return .error e
  if current == some schema then return .ok ()
  if cfg.readOnly || !cfg.createSchema then
    return .error (.config s!"schema {quoted} does not exist or is not usable by this role")
  match ← startupQueryText conn s!"CREATE SCHEMA IF NOT EXISTS {quoted}" with
  | .error e => return .error e
  | .ok _ => pure ()
  match ← startupQueryText conn "SELECT pg_catalog.current_schema()::text" with
  | .error e => return .error e
  | .ok v =>
      if v == some schema then return .ok ()
      return .error (.config s!"schema {quoted} is not first in search_path after creation")

private def finishConnect (cfg : ConnConfig) (result : Except PgError Conn) : IO (Except PgError Conn) := do
  match result with
  | .error e => return .error e
  | .ok conn =>
      match ← bindSessionSchema cfg conn with
      | .ok () => return .ok conn
      | .error e =>
          conn.close
          return .error e

/-- Run the PostgreSQL v3.0 startup handshake over a transport the caller opened.
    The caller is responsible for enforcing the TLS policy when constructing a
    custom transport and for closing that transport if the handshake fails. -/
def Conn.connectWith (cfg : ConnConfig) (transport : Transport) : IO (Except PgError Conn) := do
  try finishConnect cfg (← connectWithDeadline cfg transport (← connectionDeadline cfg))
  catch e => return .error (.transport (toString e))

private def connectOnce (cfg : ConnConfig) (deadline : Option Nat) : IO (Except PgError Conn) := do
  let transport ← match ← Transport.connect cfg deadline with
    | .ok t => pure t
    | .error e => return .error e
  let result ←
    try connectWithDeadline cfg transport deadline
    catch e => pure (.error (.transport (toString e)))
  match result with
  | .ok conn => finishConnect cfg (.ok conn)
  | .error e =>
      transport.close
      return .error e

private def shouldRetryAllowTls : PgError → Bool
  | .auth _ (some f) => f.code == SqlState.invalidAuthSpec
  | .server f => f.code == SqlState.invalidAuthSpec
  | .transport _ => true
  | _ => false

/-- Connect to PostgreSQL using the built-in TCP/TLS transport (`Transport.connect`).
    For `sslmode=allow`, tries plaintext first and falls back to TLS if the server
    rejects unencrypted startup. -/
def Conn.connect (cfg : ConnConfig) : IO (Except PgError Conn) := do
  let deadline ← connectionDeadline cfg
  match ← connectOnce cfg deadline with
  | .ok conn => return .ok conn
  | .error e =>
      if cfg.sslMode == .allow && shouldRetryAllowTls e then
        if let some endAt := deadline then
          if (← IO.monoMsNow) ≥ endAt then
            return .error e
        match ← connectOnce { cfg with sslMode := .require } deadline with
        | .ok conn => return .ok conn
        | .error _ => return .error e
      else
        return .error e

/-- Parse a `postgres://` / `postgresql://` URL and connect. -/
def Conn.connectUrl (url : String) : IO (Except PgError Conn) := do
  match ConnConfig.parseUrl url with
  | .error e => return .error e
  | .ok cfg => Conn.connect cfg

-- ============================================================================
-- Internal message dispatch & framing
-- ============================================================================

private def Conn.checkUsable (conn : Conn) : IO (Except PgError Unit) := do
  if ← conn.closed.get then
    return .error (.closed "connection is closed")
  if let some why ← conn.poisoned.get then
    return .error (.poisoned why)
  if ← conn.broken.get then
    return .error (.transport "connection transport is broken")
  return .ok ()

/-- Read the next synchronous backend message while transparently queueing
    asynchronous `NotificationResponse ('A')`, recording `ParameterStatus ('S')`,
    and discarding `NoticeResponse ('N')` so the stream never desyncs. -/
private def Conn.readSyncMessage (conn : Conn) : IO (Except PgError BackendMsg) := do
  repeat do
    match ← conn.wire.readMessage with
    | .error e =>
        conn.broken.set true
        return .error e
    | .ok (.notificationResponse n) =>
        conn.notifications.modify (·.push n)
    | .ok (.parameterStatus k v) =>
        conn.serverParams.modify (·.insert k v)
    | .ok (.noticeResponse _) =>
        pure ()
    | .ok msg =>
        return .ok msg
  return .error (.protocol "unexpected end of message loop")

private def buildRow (fields : Array FieldDesc) (rawCols : Array (Option ByteArray)) : PgRow :=
  let values := rawCols.mapIdx fun i raw =>
    let oid := (fields[i]?.map (·.typeOid)).getD Oid.unspecified
    ({ oid, raw } : PgValue)
  { fields, values }

/-- Drain a query response stream all the way to `ReadyForQuery`, updating
    `conn.txStatus`. Always drains even after `ErrorResponse` so the stream
    stays synchronized. -/
private def Conn.readQueryResponse (conn : Conn) : IO (Except PgError QueryResult) := do
  let mut fields : Array FieldDesc := #[]
  let mut rows : Array PgRow := #[]
  let mut commandTag : String := ""
  let mut rowsAffected : Nat := 0
  let mut firstErr : Option PgError := none
  let mut ready := false
  while !ready do
    match ← conn.readSyncMessage with
    | .error e => return .error e
    | .ok msg =>
        match msg with
        | .parseComplete | .bindComplete | .closeComplete | .noData
        | .emptyQueryResponse | .parameterDescription _ =>
            pure ()
        | .rowDescription fs =>
            if fs.any (fun field => field.formatCode != 0) then
              conn.markBroken
              return .error (.protocol "server returned unexpected binary result columns")
            fields := fs
            rows := #[]
        | .dataRow cols =>
            if cols.size != fields.size then
              conn.markBroken
              return .error (.protocol "DataRow column count disagrees with RowDescription")
            rows := rows.push (buildRow fields cols)
        | .commandComplete tag =>
            commandTag := tag
            rowsAffected := parseCommandTagRows tag
        | .portalSuspended =>
            conn.markBroken
            return .error (.protocol "unexpected suspended PostgreSQL result portal")
        | .errorResponse f =>
            let err := PgError.server f
            if err.isFatalConnection then
              conn.markBroken
              return .error err
            if firstErr.isNone then
              firstErr := some err
        | .readyForQuery st =>
            conn.txStatus.set st
            ready := true
        | .unknown tag _ =>
            conn.markBroken
            return .error (.protocol s!"unsupported PostgreSQL query response tag {tag}")
        | .auth _ | .backendKeyData _ _ | .parameterStatus _ _
        | .noticeResponse _ | .notificationResponse _ =>
            pure ()
  match firstErr with
  | some e => return .error e
  | none => return .ok { fields, rows, commandTag, rowsAffected }

-- ============================================================================
-- Query & command execution
-- ============================================================================

/-- Execute a Simple Query (`'Q'`). Supports DDL, transaction control, `LISTEN`,
    and multi-statement SQL strings. -/
def Conn.execSimple (conn : Conn) (sql : String) : IO (Except PgError QueryResult) := do
  if let .error e ← conn.checkUsable then return .error e
  if sql.contains '\x00' then return .error (.config "SQL text contains a NUL byte")
  if let .error e := checkFrontendSize (sql.utf8ByteSize + 6) then return .error e
  match ← conn.wire.send (encodeQuery sql) with
  | .error e =>
      conn.broken.set true
      return .error e
  | .ok () =>
      conn.readQueryResponse

/-- Execute a parameterized Extended Query (`Parse`/`Bind`/`Describe`/`Execute`/`Sync`)
    with `$1..$n` placeholders, returning full `QueryResult`. -/
def Conn.queryRaw (conn : Conn) (sql : String) (params : Array PgParam := #[]) :
    IO (Except PgError QueryResult) := do
  if let .error e ← conn.checkUsable then return .error e
  if sql.contains '\x00' then return .error (.config "SQL text contains a NUL byte")
  if params.size > 65535 then return .error (.config "PostgreSQL accepts at most 65535 parameters")
  let paramBytes := params.map (·.value)
  let paramOids := params.map (·.oid)
  let bindBytes := paramBytes.foldl (init := 16 + 6 * params.size) fun acc p =>
    match p with
    | some bs => acc + bs.size
    | none => acc
  if let .error e := checkFrontendSize bindBytes then return .error e
  if let .error e := checkFrontendSize (sql.utf8ByteSize + 8 + 4 * params.size) then return .error e
  match ← conn.wire.send (encodeExtendedQuery sql paramBytes paramOids) with
  | .error e =>
      conn.broken.set true
      return .error e
  | .ok () =>
      conn.readQueryResponse

/-- Execute a parameterized query and return its rows. -/
def Conn.query (conn : Conn) (sql : String) (params : Array PgParam := #[]) :
    IO (Except PgError (Array PgRow)) := do
  match ← conn.queryRaw sql params with
  | .ok r => return .ok r.rows
  | .error e => return .error e

/-- Execute a parameterized query expected to yield at most one row. -/
def Conn.queryOne? (conn : Conn) (sql : String) (params : Array PgParam := #[]) :
    IO (Except PgError (Option PgRow)) := do
  match ← conn.query sql params with
  | .ok rows =>
      if rows.size > 1 then return .error (.decode "" "expected at most one row")
      return .ok rows[0]?
  | .error e => return .error e

/-- Execute a parameterized DML/DDL statement and return the affected row count. -/
def Conn.exec (conn : Conn) (sql : String) (params : Array PgParam := #[]) :
    IO (Except PgError Nat) := do
  match ← conn.queryRaw sql params with
  | .ok r => return .ok r.rowsAffected
  | .error e => return .error e

/-- Execute a parameterized statement, discarding the row count. -/
def Conn.execUnit (conn : Conn) (sql : String) (params : Array PgParam := #[]) :
    IO (Except PgError Unit) := do
  match ← conn.queryRaw sql params with
  | .ok _ => return .ok ()
  | .error e => return .error e

-- `PgM` lifted verbs

def execSimple (sql : String) : PgM QueryResult := fun conn =>
  ExceptT.mk (conn.execSimple sql)

def queryRaw (sql : String) (params : Array PgParam := #[]) : PgM QueryResult := fun conn =>
  ExceptT.mk (conn.queryRaw sql params)

def query (sql : String) (params : Array PgParam := #[]) : PgM (Array PgRow) := fun conn =>
  ExceptT.mk (conn.query sql params)

def queryOne? (sql : String) (params : Array PgParam := #[]) : PgM (Option PgRow) := fun conn =>
  ExceptT.mk (conn.queryOne? sql params)

def exec (sql : String) (params : Array PgParam := #[]) : PgM Nat := fun conn =>
  ExceptT.mk (conn.exec sql params)

def execUnit (sql : String) (params : Array PgParam := #[]) : PgM Unit := fun conn =>
  ExceptT.mk (conn.execUnit sql params)

-- ============================================================================
-- Transactions (shared `LeanDb.runTxWith` state machine)
-- ============================================================================

/-- Build a `LeanDb.TxHandle PgError` for `conn` with the given top-level
    `beginSql` (`"BEGIN"` or `"BEGIN READ ONLY"`). -/
def Conn.txHandle (conn : Conn) (beginSql : String := "BEGIN") : LeanDb.TxHandle PgError where
  beginSql := beginSql
  txDepth := conn.txDepth
  poisoned := conn.poisoned
  execSql := fun sql => do
    let before ← conn.getTxStatus
    if sql == beginSql && before != .idle then
      return .error (.config "cannot start a managed transaction inside an unmanaged transaction")
    if sql == "COMMIT" && before == .idle then
      return .error (.protocol "managed PostgreSQL transaction ended before COMMIT")
    match ← conn.execSimple sql with
    | .ok result =>
        if sql == "COMMIT" && result.commandTag == "ROLLBACK" then
          return .error (.server {
            code := SqlState.inFailedSqlTransaction
            message := "PostgreSQL rolled back the failed transaction instead of committing"
          })
        return .ok ()
    | .error e => return .error e
  mkPoisoned := PgError.poisoned
  errMessage := PgError.message
  hostError := fun e => .transport (toString e)

/-- Run `act` inside `BEGIN … COMMIT` (or `SAVEPOINT _leandb_tx_<d>` when nested).
    `.commit v` commits/releases the scope; `.abort e` rolls back and yields `.error e`;
    a `PgError` or host exception rolls back and re-raises. A failed rollback
    poisons the connection (`PgError.poisoned`). -/
def transaction (act : PgM (LeanDb.Tx ε α)) : PgM (Except ε α) := fun conn =>
  ExceptT.mk (LeanDb.runTxWith (conn.txHandle "BEGIN") (act conn).run)

/-- `transaction` for bodies that cannot abort with a domain value. -/
def withTransaction (act : PgM α) : PgM α := do
  match ← transaction (ε := Empty) (.commit <$> act) with
  | .ok a => return a
  | .error e => nomatch e

/-- Run `act` in a single REPEATABLE READ, READ ONLY snapshot. A nested call
    can reuse an existing managed read-only snapshot of sufficient isolation. -/
def readOnlyTransaction (act : PgM (LeanDb.Tx ε α)) : PgM (Except ε α) := fun conn => ExceptT.mk do
  if (← conn.getTxDepth) > 0 then
    let result ← conn.queryOne? "SELECT current_setting('transaction_read_only'), current_setting('transaction_isolation')"
    match result with
    | .error e => return .error e
    | .ok none => return .error (.protocol "missing PostgreSQL transaction settings")
    | .ok (some row) =>
        match row.getAs (α := String) 0, row.getAs (α := String) 1 with
        | .ok "on", .ok "repeatable read"
        | .ok "on", .ok "serializable" => pure ()
        | .error e, _ | _, .error e => return .error e
        | _, _ => return .error (.config "cannot nest a read-only snapshot inside this transaction")
  LeanDb.runTxWith (conn.txHandle "BEGIN ISOLATION LEVEL REPEATABLE READ READ ONLY") (act conn).run

/-- `readOnlyTransaction` for bodies that cannot abort with a domain value. -/
def withReadOnlyTransaction (act : PgM α) : PgM α := do
  match ← readOnlyTransaction (ε := Empty) (.commit <$> act) with
  | .ok a => return a
  | .error e => nomatch e

/-- Run `act` inside a savepoint (`SAVEPOINT _leandb_tx_<d>`) when inside a
    transaction (or `BEGIN` at depth 0). Recoverable server/decode errors
    (e.g. `23505` unique violation, `23503` FK violation) roll back only the
    inner savepoint and return `.ok (.error e)` so PostgreSQL exits `25P02`
    aborted state and the enclosing transaction remains usable. Fatal
    connection errors or rollback failures propagate as outer `PgM` errors. -/
def withSavepoint (act : PgM α) : PgM (Except PgError α) := fun conn => ExceptT.mk do
  let wrapped : PgM (LeanDb.Tx PgError α) := fun c => ExceptT.mk do
    match ← (act c).run with
    | .ok a => return .ok (.commit a)
    | .error e =>
        if e.isFatalConnection then return .error e
        else return .ok (.abort e)
  LeanDb.runTxWith (conn.txHandle "BEGIN") (wrapped conn).run

-- Convenience methods directly on `Conn`

def Conn.transaction (conn : Conn) (act : PgM (LeanDb.Tx ε α)) :
    IO (Except PgError (Except ε α)) :=
  PgM.run conn (LeanDb.Postgres.transaction act)

def Conn.withTransaction (conn : Conn) (act : PgM α) : IO (Except PgError α) :=
  PgM.run conn (LeanDb.Postgres.withTransaction act)

def Conn.readOnlyTransaction (conn : Conn) (act : PgM (LeanDb.Tx ε α)) :
    IO (Except PgError (Except ε α)) :=
  PgM.run conn (LeanDb.Postgres.readOnlyTransaction act)

def Conn.withReadOnlyTransaction (conn : Conn) (act : PgM α) : IO (Except PgError α) :=
  PgM.run conn (LeanDb.Postgres.withReadOnlyTransaction act)

def Conn.withSavepoint (conn : Conn) (act : PgM α) : IO (Except PgError (Except PgError α)) :=
  PgM.run conn (LeanDb.Postgres.withSavepoint act)

-- ============================================================================
-- Asynchronous LISTEN/NOTIFY queue & wait
-- ============================================================================

/-- Drain all queued asynchronous notifications received so far (FIFO). -/
def Conn.drainNotifications (conn : Conn) : IO (Array PgNotification) :=
  conn.notifications.modifyGet fun ns => (ns, #[])

private def Conn.popNotification? (conn : Conn) : IO (Option PgNotification) :=
  conn.notifications.modifyGet fun ns =>
    if ns.isEmpty then (none, #[])
    else (some ns[0]!, ns.extract 1 ns.size)

/-- Wake any task currently blocked in `waitNotification` or
    `waitNotificationTimeout` without closing the connection. -/
def Conn.cancelWait (conn : Conn) : IO Unit :=
  conn.wire.transport.cancelRecv

private def Conn.readNotification (conn : Conn) (wait : IO (Except PgError Bool)) :
    IO (Except PgError (Option PgNotification)) := do
  if let some n ← conn.popNotification? then
    return .ok (some n)
  repeat do
    if ← conn.closed.get then return .ok none
    if let .error e ← conn.checkUsable then return .error e
    match ← conn.wire.readMessageWith wait with
    | .error e =>
        if ← conn.closed.get then return .ok none
        conn.markBroken
        return .error e
    | .ok none => return .ok none
    | .ok (some (.notificationResponse n)) => return .ok (some n)
    | .ok (some (.parameterStatus key value)) =>
        conn.serverParams.modify (·.insert key value)
    | .ok (some (.noticeResponse _)) => pure ()
    | .ok (some (.errorResponse fields)) =>
        conn.markBroken
        return .error (.server fields)
    | .ok (some _) =>
        conn.markBroken
        return .error (.protocol "unexpected message on PostgreSQL listener")
  return .ok none

/-- Wait until the next `LISTEN`/`NOTIFY` notification arrives on `conn`.
    Returns `.ok none` if the connection is closed or the wait is cancelled. -/
def Conn.waitNotification (conn : Conn) : IO (Except PgError (Option PgNotification)) :=
  conn.readNotification conn.wire.transport.waitReadable

/-- Wait up to `timeoutMs` milliseconds for the next notification on `conn`.
    Returns `.ok none` on timeout, cancellation, or connection close. -/
def Conn.waitNotificationTimeout (conn : Conn) (timeoutMs : Nat) :
    IO (Except PgError (Option PgNotification)) := do
  let deadline := (← IO.monoMsNow) + timeoutMs
  conn.readNotification (waitBefore conn.wire.transport deadline)

/-- Cheap liveness probe for an idle connection about to be reused. An idle
    session has nothing to say; if bytes are pending (typically a FATAL
    `ErrorResponse` from `pg_terminate_backend`, an idle-session timeout, or EOF)
    the connection is marked broken and `false` is returned. -/
def Conn.probeIdle (conn : Conn) (timeoutMs : Nat := 1) : IO Bool := do
  unless ← conn.isHealthy do return false
  if ← conn.wire.hasBufferedData then
    conn.markBroken
    return false
  let ready ← try conn.wire.transport.waitReadableTimeout timeoutMs
    catch e => pure (.error (.transport (toString e)))
  match ready with
  | .ok false => return true
  | _ =>
      conn.markBroken
      return false

end LeanDb.Postgres
