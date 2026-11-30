import Std.Internal.UV.TCP
import Std.Internal.UV.DNS
import Std.Internal.UV.Timer
import Std.Net.Addr
import LeanDb.Postgres.Error

namespace LeanDb.Postgres

/-! # Connection configuration, URI parsing, TCP and native TLS transport

Built-in TCP transport runs over Lean 4.36.0's libuv bindings
(`Std.Internal.UV.TCP` + `Std.Internal.UV.DNS`). Native PostgreSQL TLS
(`SSLRequest` + OpenSSL/LibreSSL memory BIOs via `LeanDbPgTls`) supports
`sslmode=disable|allow|prefer|require|verify-ca|verify-full` with
`sslrootcert`, `sslcert`, and `sslkey`.

`Transport.tcp` remains plaintext-only and fails closed on `sslmode=require`,
`verify-ca`, and `verify-full`. `Transport.connect` (used by `Conn.connect`)
performs `SSLRequest` negotiation and TLS upgrade without ever silently
downgrading `require`/`verify-*` to plaintext.
-/

/-- PostgreSQL SSL/TLS connection policy (matching `libpq` `sslmode`). -/
inductive SslMode where
  | disable
  | allow
  | prefer
  | require
  | verifyCa
  | verifyFull
  deriving Repr, BEq, DecidableEq, Inhabited

def SslMode.ofString? (s : String) : Option SslMode :=
  match s.toLower with
  | "disable" => some .disable
  | "allow" => some .allow
  | "prefer" => some .prefer
  | "require" => some .require
  | "verify-ca" => some .verifyCa
  | "verify-full" => some .verifyFull
  | _ => none

def SslMode.toString : SslMode → String
  | .disable => "disable"
  | .allow => "allow"
  | .prefer => "prefer"
  | .require => "require"
  | .verifyCa => "verify-ca"
  | .verifyFull => "verify-full"

instance : ToString SslMode := ⟨SslMode.toString⟩

/-- True when TLS encryption is mandatory (must fail closed without TLS). -/
def SslMode.requiresTls : SslMode → Bool
  | .require | .verifyCa | .verifyFull => true
  | .disable | .allow | .prefer => false

/-- Connection parameters for a PostgreSQL server. -/
structure ConnConfig where
  host : String := "127.0.0.1"
  port : UInt16 := 5432
  user : String := "postgres"
  password : String := ""
  database : String := "postgres"
  sslMode : SslMode := .prefer
  sslRootCert : Option String := none
  sslCert : Option String := none
  sslKey : Option String := none
  sslPassword : Option String := none
  applicationName : String := "leandb"
  searchPath : Option String := none
  /-- Maximum time for DNS, TCP connection, and the startup handshake.
      Zero disables the deadline. -/
  connectTimeoutMs : Nat := 10000
  /-- Allow the server to request the plaintext password. Enable this only
      over a separately verified secure transport or for a local test server. -/
  allowCleartextPassword : Bool := false
  /-- Additional PostgreSQL startup session parameters (`key = value`). -/
  extraParams : List (String × String) := []
  /-- Bind every session of this config to one PostgreSQL schema. The schema is
      quoted and placed first in `search_path` at startup (so it is re-applied on
      every reconnect), migrations and LeanDB metadata live inside it, and the
      connection fails closed if `current_schema()` does not resolve to it. -/
  schema : Option String := none
  /-- Open every session with `default_transaction_read_only = on`. -/
  readOnly : Bool := false
  /-- With `schema` set and `readOnly = false`, run `CREATE SCHEMA IF NOT EXISTS`
      on connect when the schema is missing. -/
  createSchema : Bool := true
  /-- Largest backend message accepted from the server (clamped to 1 GiB). -/
  maxMessageBytes : Nat := 64 * 1024 * 1024
  deriving BEq, Inhabited

/-- PostgreSQL `NAMEDATALEN - 1`: longest identifier the server keeps untruncated. -/
def maxIdentifierBytes : Nat := 63

/-- Validate a PostgreSQL identifier (nonempty, no NUL, at most 63 UTF-8 bytes). -/
def validateIdentifier (subject name : String) : Except PgError Unit := do
  if name.isEmpty then throw (.config s!"{subject}: PostgreSQL identifier must not be empty")
  if name.contains '\x00' then throw (.config s!"{subject}: PostgreSQL identifier contains a NUL byte")
  if name.utf8ByteSize > maxIdentifierBytes then
    throw (.config s!"{subject}: PostgreSQL identifier exceeds {maxIdentifierBytes} UTF-8 bytes")

/-- Double-quote a PostgreSQL identifier after validating it. -/
def quoteIdentChecked (subject name : String) : Except PgError String := do
  validateIdentifier subject name
  return "\"" ++ name.replace "\"" "\"\"" ++ "\""

/-- `"schema"."relation"` with both parts validated and quoted. -/
def qualifyChecked (schema relation : String) : Except PgError String := do
  return s!"{← quoteIdentChecked "schema" schema}.{← quoteIdentChecked "relation" relation}"

/-- The `search_path` value installed for a schema-bound config, if any. -/
def ConnConfig.schemaSearchPath? (cfg : ConnConfig) : Except PgError (Option String) := do
  match cfg.schema with
  | none => return none
  | some schema =>
      let quoted ← quoteIdentChecked "schema" schema
      let tail := match cfg.searchPath with
        | some extra => if extra.all Char.isWhitespace then "" else s!", {extra}"
        | none => ", public"
      return some s!"{quoted}{tail}"

/-- Validate options that are not checked elsewhere before connecting. -/
def ConnConfig.validate (cfg : ConnConfig) : Except PgError Unit := do
  discard cfg.schemaSearchPath?
  if cfg.maxMessageBytes < 5 then
    throw (.config "maxMessageBytes must be at least 5")

instance : Repr ConnConfig where
  reprPrec c _ :=
    let rootCert := match c.sslRootCert with | some p => s!", sslrootcert={repr p}" | none => ""
    let clientCert := match c.sslCert with | some p => s!", sslcert={repr p}" | none => ""
    let clientKey := match c.sslKey with | some _ => ", sslkey=<redacted>" | none => ""
    let keyPass := match c.sslPassword with | some _ => ", sslpassword=<redacted>" | none => ""
    let schema := match c.schema with | some s => s!", schema={repr s}" | none => ""
    let ro := if c.readOnly then ", read_only" else ""
    f!"ConnConfig({repr c.host}:{c.port}, user={repr c.user}, db={repr c.database}, sslmode={c.sslMode}{rootCert}{clientCert}{clientKey}{keyPass}{schema}{ro})"

private def hexNibble? (b : UInt8) : Option UInt8 :=
  if 48 ≤ b && b ≤ 57 then some (b - 48)
  else if 97 ≤ b && b ≤ 102 then some (b - 87)
  else if 65 ≤ b && b ≤ 70 then some (b - 55)
  else none

/-- Decode RFC 3986 percent-encoding (`%XX`). -/
private def percentDecode (s : String) : Except PgError String := do
  let bytes := s.toUTF8
  let mut out := ByteArray.emptyWithCapacity bytes.size
  let mut i := 0
  while i < bytes.size do
    let b := bytes.get! i
    if b == 37 then -- '%'
      if i + 2 >= bytes.size then
        throw (.config "truncated percent escape in PostgreSQL URL")
      let some hi := hexNibble? (bytes.get! (i + 1))
        | throw (.config "invalid percent escape in PostgreSQL URL")
      let some lo := hexNibble? (bytes.get! (i + 2))
        | throw (.config "invalid percent escape in PostgreSQL URL")
      out := out.push ((hi <<< 4) ||| lo)
      i := i + 3
    else
      out := out.push b
      i := i + 1
  match String.fromUTF8? out with
  | some decoded =>
      if decoded.contains '\x00' then throw (.config "PostgreSQL URL contains a NUL byte")
      return decoded
  | none => throw (.config "invalid UTF-8 after percent-decoding URL component")

private def splitOnce (s : String) (sep : Char) : Option (String × String) :=
  match s.splitOn (String.singleton sep) with
  | [] | [_] => none
  | head :: tail => some (head, String.intercalate (String.singleton sep) tail)

private def splitLastOnce (s : String) (sep : Char) : Option (String × String) :=
  match s.splitOn (String.singleton sep) with
  | [] | [_] => none
  | parts =>
      let init := parts.dropLast
      let last := parts.getLast!
      some (String.intercalate (String.singleton sep) init, last)

private def parsePort (s : String) : Except PgError UInt16 := do
  let some n := s.toNat?
    | throw (.config "invalid PostgreSQL port")
  if n == 0 || n > 65535 then
    throw (.config "PostgreSQL port out of range (1..65535)")
  return n.toUInt16

private def parseHostPort (authority : String) : Except PgError (String × Option UInt16) := do
  if authority.isEmpty then
    return ("127.0.0.1", none)
  if authority.startsWith "[" then
    match splitOnce (authority.drop 1).toString ']' with
    | none => throw (.config "unclosed IPv6 bracket in host")
    | some (ipv6, rest) =>
        if rest.isEmpty then
          return (ipv6, none)
        else if rest.startsWith ":" then
          let port ← parsePort (rest.drop 1).toString
          return (ipv6, some port)
        else
          throw (.config "unexpected trailing characters after IPv6 host")
  else
    match splitLastOnce authority ':' with
    | none =>
        let host ← percentDecode authority
        return (if host.isEmpty then "127.0.0.1" else host, none)
    | some (h, p) =>
        let host ← percentDecode h
        let port ← if p.isEmpty then pure none else some <$> parsePort p
        return (if host.isEmpty then "127.0.0.1" else host, port)

/-- Parse a `postgres://` or `postgresql://` connection URI into `ConnConfig`. -/
def ConnConfig.parseUrl (url : String) : Except PgError ConnConfig := do
  let rest ←
    if url.startsWith "postgresql://" then
      pure (url.drop 13).toString
    else if url.startsWith "postgres://" then
      pure (url.drop 11).toString
    else
      throw (.config "PostgreSQL URL must start with postgres:// or postgresql://")
  let (beforeQuery, queryStr) :=
    match splitOnce rest '?' with
    | some (a, q) => (a, some q)
    | none => (rest, none)
  let (authority, pathPart) :=
    match splitOnce beforeQuery '/' with
    | some (a, p) => (a, some p)
    | none => (beforeQuery, none)
  let (userInfo?, hostPortStr) :=
    match splitLastOnce authority '@' with
    | some (u, h) => (some u, h)
    | none => (none, authority)
  let mut cfg : ConnConfig := {}
  if let some uinfo := userInfo? then
    match splitOnce uinfo ':' with
    | some (u, p) =>
        let user ← percentDecode u
        let password ← percentDecode p
        if !user.isEmpty then cfg := { cfg with user }
        cfg := { cfg with password }
    | none =>
        let user ← percentDecode uinfo
        if !user.isEmpty then cfg := { cfg with user }
  let (host, port?) ← parseHostPort hostPortStr
  cfg := { cfg with host }
  if let some port := port? then
    cfg := { cfg with port }
  let mut database ← percentDecode (pathPart.getD "")
  if let some qs := queryStr then
    for pair in qs.splitOn "&" do
      if pair.isEmpty then continue
      let (rawK, rawV) :=
        match splitOnce pair '=' with
        | some (k, v) => (k, v)
        | none => (pair, "")
      let key ← percentDecode rawK
      let val ← percentDecode rawV
      match key.toLower with
      | "sslmode" =>
          let some mode := SslMode.ofString? val
            | throw (.config "unknown sslmode")
          cfg := { cfg with sslMode := mode }
      | "application_name" =>
          cfg := { cfg with applicationName := val }
      | "search_path" =>
          cfg := { cfg with searchPath := if val.isEmpty then none else some val }
      | "connect_timeout" =>
          let some secs := val.toNat?
            | throw (.config "invalid connect_timeout")
          cfg := { cfg with connectTimeoutMs := secs * 1000 }
      | "allow_cleartext_password" =>
          match val with
          | "true" => cfg := { cfg with allowCleartextPassword := true }
          | "false" => cfg := { cfg with allowCleartextPassword := false }
          | _ => throw (.config "allow_cleartext_password must be true or false")
      | "user" =>
          if !val.isEmpty then cfg := { cfg with user := val }
      | "password" =>
          cfg := { cfg with password := val }
      | "dbname" =>
          if !val.isEmpty then database := val
      | "host" =>
          if !val.isEmpty then cfg := { cfg with host := val }
      | "port" =>
          cfg := { cfg with port := ← parsePort val }
      | "options" =>
          cfg := { cfg with extraParams := cfg.extraParams ++ [("options", val)] }
      | "client_encoding" =>
          -- Always UTF8 in startup; reject explicit non-UTF8.
          if val.toUpper != "UTF8" && val.toUpper != "UTF-8" then
            throw (.config "only client_encoding=UTF8 is supported")
      | "channel_binding" =>
          unless val == "disable" || val == "prefer" do
            throw (.config "only channel_binding=disable or prefer is supported")
      | "target_session_attrs" =>
          unless val == "any" do
            throw (.config "only target_session_attrs=any is supported")
      | "sslrootcert" =>
          cfg := { cfg with sslRootCert := if val.isEmpty then none else some val }
      | "sslcert" =>
          cfg := { cfg with sslCert := if val.isEmpty then none else some val }
      | "sslkey" =>
          cfg := { cfg with sslKey := if val.isEmpty then none else some val }
      | "sslpassword" =>
          cfg := { cfg with sslPassword := if val.isEmpty then none else some val }
      | "schema" =>
          cfg := { cfg with schema := if val.isEmpty then none else some val }
      | "read_only" =>
          match val with
          | "true" | "on" | "1" => cfg := { cfg with readOnly := true }
          | "false" | "off" | "0" => cfg := { cfg with readOnly := false }
          | _ => throw (.config "read_only must be true or false")
      | "keepalives" | "keepalives_idle" | "keepalives_interval" | "keepalives_count" =>
          throw (.config s!"unsupported client option {key}")
      | other =>
          cfg := { cfg with extraParams := cfg.extraParams ++ [(other, val)] }
  if cfg.sslCert.isSome != cfg.sslKey.isSome then
    throw (.config "sslcert and sslkey must both be specified together")
  cfg.validate
  return { cfg with database := if database.isEmpty then cfg.user else database }

/-- Pluggable byte-stream transport beneath the PostgreSQL v3.0 wire protocol. -/
structure Transport where
  send : ByteArray → IO (Except PgError Unit)
  recv : Nat → IO (Except PgError (Option ByteArray))
  /-- Block until data is readable on the underlying stream (`false` on close/cancel). -/
  waitReadable : IO (Except PgError Bool)
  /-- Block until data is readable or `timeoutMs` elapses (`false` on timeout/close/cancel). -/
  waitReadableTimeout : Nat → IO (Except PgError Bool)
  /-- Unblock any pending `recv` or `waitReadable`. Idempotent. -/
  cancelRecv : IO Unit
  /-- Close the transport cleanly. Idempotent. -/
  close : IO Unit

private def awaitTimeout (task : Task α) (timeoutMs : Nat) : IO (Option α) := do
  let timer ← Std.Internal.UV.Timer.mk (min timeoutMs UInt64.size.pred).toUInt64 false
  try
    let expiration ← timer.next
    IO.waitAny [task.map some (sync := true), expiration.result?.map (fun _ => none) (sync := true)]
  finally
    timer.stop

private def awaitPromise (p : IO.Promise (Except IO.Error α)) (ctx : String)
    (deadline : Option Nat := none) : IO (Except PgError α) := do
  let result ← match deadline with
    | none => pure (some (← IO.wait p.result?))
    | some endAt => awaitTimeout p.result? (endAt - (← IO.monoMsNow))
  match result with
  | none => return .error (.transport s!"{ctx}: connection deadline expired")
  | some none => return .error (.transport s!"{ctx}: operation cancelled")
  | some (some (.error e)) => return .error (.transport s!"{ctx}: {e}")
  | some (some (.ok a)) => return .ok a

private def resolveAddresses (host : String) (port : UInt16) (deadline : Option Nat) :
    IO (Except PgError (Array Std.Net.SocketAddress)) := do
  let cleanHost :=
    if host.startsWith "[" && host.endsWith "]" then
      ((host.drop 1).dropEnd 1).toString
    else
      host
  if let some v4 := Std.Net.IPv4Addr.ofString cleanHost then
    return .ok #[.v4 { addr := v4, port }]
  if let some v6 := Std.Net.IPv6Addr.ofString cleanHost then
    return .ok #[.v6 { addr := v6, port }]
  let result ←
    try
      let p ← Std.Internal.UV.DNS.getAddrInfo cleanHost (toString port) 0
      awaitPromise p s!"DNS resolution for {cleanHost}" deadline
    catch e =>
      pure (.error (.transport s!"DNS resolution for {cleanHost}: {e}"))
  match result with
  | .error e => return .error e
  | .ok ips =>
      if ips.isEmpty then
        return .error (.transport s!"DNS resolution returned no addresses for {cleanHost}")
      let addrs := ips.map fun ip =>
        match ip with
        | .v4 a => Std.Net.SocketAddress.v4 { addr := a, port }
        | .v6 a => Std.Net.SocketAddress.v6 { addr := a, port }
      return .ok addrs

/-- Open a plain TCP transport without checking `sslMode`. Used internally by
    `Transport.tcp` and `Transport.connect`. -/
def Transport.openRawTcp (cfg : ConnConfig) (deadline? : Option Nat := none) :
    IO (Except PgError Transport) := do
  let deadline ← match deadline? with
    | some d => pure (some d)
    | none =>
        if cfg.connectTimeoutMs == 0 then pure none
        else pure (some ((← IO.monoMsNow) + cfg.connectTimeoutMs))
  let addrs ← match ← resolveAddresses cfg.host cfg.port deadline with
    | .ok a => pure a
    | .error e => return .error e
  let mut connected : Option Std.Internal.UV.TCP.Socket := none
  let mut lastErr : String := s!"unable to connect to {cfg.host}:{cfg.port}"
  for addr in addrs do
    if connected.isSome then break
    if let some endAt := deadline then
      if (← IO.monoMsNow) ≥ endAt then
        return .error (.transport "PostgreSQL connection deadline expired")
    let sockRes : Except IO.Error Std.Internal.UV.TCP.Socket ←
      try .ok <$> Std.Internal.UV.TCP.Socket.new
      catch e => pure (.error e)
    match sockRes with
    | .error e =>
        lastErr := s!"socket creation failed: {e}"
    | .ok sock =>
        let connRes ←
          try
            let p ← sock.connect addr
            awaitPromise p s!"TCP connect to {addr}" deadline
          catch e =>
            pure (.error (.transport s!"TCP connect to {addr}: {e}"))
        match connRes with
        | .ok () =>
            try sock.noDelay catch _ => pure ()
            connected := some sock
        | .error e =>
            lastErr := e.message
  let some sock := connected
    | return .error (.transport lastErr)
  let socket ← IO.mkRef (some sock)
  return .ok {
    send := fun bytes => do
      let some sock ← socket.get | return .error (.closed "transport is closed")
      if bytes.isEmpty then return .ok ()
      try
        let p ← sock.send #[bytes]
        awaitPromise p "TCP send"
      catch e =>
        return .error (.transport s!"TCP send: {e}")
    recv := fun maxBytes => do
      let some sock ← socket.get | return .ok none
      try
        let p ← sock.recv? maxBytes.toUInt64
        match p.result?.get with
        | none => return .ok none
        | some (.error e) => return .error (.transport s!"TCP recv: {e}")
        | some (.ok chunk?) => return .ok chunk?
      catch e =>
        return .error (.transport s!"TCP recv: {e}")
    waitReadable := do
      let some sock ← socket.get | return .ok false
      try
        let p ← sock.waitReadable
        match p.result?.get with
        | none => return .ok false
        | some (.error e) => return .error (.transport s!"TCP waitReadable: {e}")
        | some (.ok true) => return .ok true
        | some (.ok false) => return .error (.transport "unexpected EOF from PostgreSQL server")
      catch e =>
        return .error (.transport s!"TCP waitReadable: {e}")
    waitReadableTimeout := fun timeoutMs => do
      let some sock ← socket.get | return .ok false
      try
        let readP ← sock.waitReadable
        match ← awaitTimeout readP.result? timeoutMs with
        | some (some (.ok true)) => return .ok true
        | some (some (.ok false)) => return .error (.transport "unexpected EOF from PostgreSQL server")
        | some (some (.error e)) => return .error (.transport s!"TCP waitReadable: {e}")
        | some none => return .ok false
        | none =>
            sock.cancelRecv
            return .ok false
      catch e =>
        try sock.cancelRecv catch _ => pure ()
        return .error (.transport s!"TCP waitReadableTimeout: {e}")
    cancelRecv := do
      if let some sock ← socket.get then
        try sock.cancelRecv catch _ => pure ()
    close := do
      if let some sock ← socket.modifyGet (fun current => (current, none)) then
        try sock.cancelRecv catch _ => pure ()
        try
          let p ← sock.shutdown
          let _ ← IO.wait p.result?
          pure ()
        catch _ => pure ()
  }

/-- Open a plain TCP transport via Lean's built-in libuv TCP and DNS.
    Fails closed when `sslMode` requires TLS (`require`, `verify-ca`, `verify-full`)
    or when connecting to a non-local host without `sslmode=disable`. -/
def Transport.tcp (cfg : ConnConfig) : IO (Except PgError Transport) := do
  let localHost := ["127.0.0.1", "::1", "[::1]", "localhost"].contains cfg.host.toLower
  if cfg.sslMode.requiresTls || (!localHost && cfg.sslMode != .disable) then
    return .error (.transport
      s!"sslmode={cfg.sslMode} requires TLS; use Transport.connect or supply a TLS transport")
  Transport.openRawTcp cfg

end LeanDb.Postgres
