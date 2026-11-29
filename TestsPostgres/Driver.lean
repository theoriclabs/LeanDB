import LeanDb.Postgres
import LeanDb.Postgres.Pool

namespace TestsPostgres.Driver

open LeanDb.Postgres

private def check (pass : Bool) (message : String) : IO Unit :=
  unless pass do throw (IO.userError message)

private def expect [ToString ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error err => throw (IO.userError (toString err))

private def expectState (result : Except PgError α) (sqlState : String) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"expected SQLSTATE {sqlState}, operation succeeded")
  | .error err => check (err.sqlState? == some sqlState) s!"expected SQLSTATE {sqlState}, got {err}"

private def scriptedTransport (chunks : List (Option ByteArray)) :
    IO (Transport × IO.Ref (Array ByteArray)) := do
  let pending ← IO.mkRef chunks
  let writes ← IO.mkRef #[]
  let ready : IO (Except PgError Bool) := do
    pending.modifyGet fun
      | none :: tail => (.ok false, tail)
      | [] => (.ok false, [])
      | chunks => (.ok true, chunks)
  let transport : Transport := {
    send := fun data => do
      writes.modify (·.push data)
      return .ok ()
    recv := fun _ =>
      pending.modifyGet fun
        | head :: tail => (.ok head, tail)
        | [] => (.ok none, [])
    waitReadable := ready
    waitReadableTimeout := fun _ => ready
    cancelRecv := pure ()
    close := pure ()
  }
  return (transport, writes)

private def waitAtMost (task : Task α) (failure : String) : IO α := do
  let timer ← Std.Internal.UV.Timer.mk 2000 false
  try
    let timeout ← timer.next
    let result ← IO.waitAny [task.map some (sync := true), timeout.result?.map (fun _ => none)]
    let some result := result | throw (IO.userError failure)
    return result
  finally
    timer.stop

private def checkPoolShutdown : IO Unit := do
  let active ← IO.Promise.new
  let release ← IO.Promise.new
  let pool ← expect (← Pool.new {
    conn := {}
    maxConnections := 1
    minIdle := 1
    makeTransport := some (fun _ => do
      let (transport, _) ← scriptedTransport [
        some ⟨#[0x52, 0, 0, 0, 8, 0, 0, 0, 0, 0x5A, 0, 0, 0, 5, 0x49]⟩
      ]
      return .ok transport)
  })
  let holder ← IO.asTask (prio := .dedicated) (pool.withConn (fun _ => ExceptT.mk do
    active.resolve ()
    let _ ← IO.wait release.result?
    return .ok ()))
  try
    let _ ← waitAtMost active.result? "pool did not issue its first lease"
    let waiterStarted ← IO.Promise.new
    let waiter ← IO.asTask (prio := .dedicated) do
      waiterStarted.resolve ()
      pool.withConn (pure ())
    let _ ← waitAtMost waiterStarted.result? "second lease request did not start"
    IO.sleep 20
    check ((← pool.stats) == (0, 1)) "pool exceeded its connection limit"
    pool.close
    match ← expect (← waitAtMost waiter "pool close did not wake a pending lease") with
    | .error (.closed _) => pure ()
    | _ => throw (IO.userError "pending lease succeeded after pool shutdown")
  finally
    pool.close
    release.resolve ()
  let result ← waitAtMost holder "active lease failed to return after pool shutdown"
  expect (← expect result)

private def pgFrame (tag : UInt8) (body : ByteArray) : ByteArray :=
  let len : UInt32 := (body.size + 4).toUInt32
  ByteArray.empty
    |>.push tag
    |>.push (len >>> 24).toUInt8
    |>.push (len >>> 16).toUInt8
    |>.push (len >>> 8).toUInt8
    |>.push len.toUInt8
    |>.append body

private def cstr (s : String) : ByteArray :=
  s.toUTF8.push 0

private def startupOkBytes : ByteArray :=
  pgFrame 0x52 ⟨#[0, 0, 0, 0]⟩ ++ pgFrame 0x5A ⟨#[0x49]⟩

private def cmdCompleteBytes (tag : String) (tx : UInt8 := 0x49) : ByteArray :=
  pgFrame 0x43 (cstr tag) ++ pgFrame 0x5A ⟨#[tx]⟩

private def errorResponseBytes (sqlState message : String) (tx : UInt8 := 0x49) : ByteArray :=
  let body :=
    (ByteArray.empty.push 0x53 ++ cstr "ERROR")
    ++ (ByteArray.empty.push 0x56 ++ cstr "ERROR")
    ++ (ByteArray.empty.push 0x43 ++ cstr sqlState)
    ++ (ByteArray.empty.push 0x4D ++ cstr message)
    |>.push 0
  pgFrame 0x45 body ++ pgFrame 0x5A ⟨#[tx]⟩

private def checkRetryAndClassification : IO Unit := do
  let serErr : PgError := .server { code := "40001", message := "could not serialize access due to concurrent update" }
  let dlErr : PgError := .server { code := "40P01", message := "deadlock detected" }
  let uniqErr : PgError := .server { code := "23505", message := "duplicate key value" }
  check (serErr.isSerializationFailure && serErr.isRetryableLocking && !serErr.isDeadlockDetected)
    "40001 classification failed"
  check (dlErr.isDeadlockDetected && dlErr.isRetryableLocking && !dlErr.isSerializationFailure)
    "40P01 classification failed"
  check (!uniqErr.isRetryableLocking) "23505 wrongly classified as retryable"
  check (serErr.toDbFault.isRetryable && dlErr.toDbFault.isRetryable && !uniqErr.toDbFault.isRetryable)
    "toDbFault retryable classification mismatch"
  check (match serErr.toDbError, dlErr.toDbError with | .busy _, .busy _ => true | _, _ => false)
    "toDbError did not map 40001/40P01 to .busy"

  -- Scripted Pool.withRetry: 40001 -> 40P01 -> success (reusing pooled connection)
  let attempts ← IO.mkRef 0
  let pool ← expect (← Pool.new {
    conn := {}
    maxConnections := 1
    makeTransport := some fun _ => do
      let pending ← IO.mkRef [some startupOkBytes]
      let firstSend ← IO.mkRef true
      let t : Transport := {
        send := fun _ => do
          let isStartup ← firstSend.modifyGet fun f => (f, false)
          if isStartup then return .ok ()
          let n ← attempts.modifyGet fun k => (k + 1, k + 1)
          let reply := match n with
            | 1 => errorResponseBytes "40001" "could not serialize access"
            | 2 => errorResponseBytes "40P01" "deadlock detected"
            | _ => cmdCompleteBytes "SELECT 1"
          pending.modify (· ++ [some reply])
          return .ok ()
        recv := fun _ => pending.modifyGet fun | h :: tail => (.ok h, tail) | [] => (.ok none, [])
        waitReadable := pending.modifyGet fun | [] => (.ok false, []) | xs => (.ok true, xs)
        waitReadableTimeout := fun _ => pending.modifyGet fun | [] => (.ok false, []) | xs => (.ok true, xs)
        cancelRecv := pure ()
        close := pure ()
      }
      return .ok t
  })
  try
    let res ← expect (← pool.withRetry 4 0 do
      let r ← execSimple "SELECT 1"
      return r.commandTag)
    check (res == "SELECT 1") "Pool.withRetry did not return final result"
    check ((← attempts.get) == 3) s!"expected 3 attempts, got {← attempts.get}"
  finally
    pool.close

  -- Non-retryable 23505 must not retry
  let uniqAttempts ← IO.mkRef 0
  let pool2 ← expect (← Pool.new {
    conn := {}
    maxConnections := 1
    makeTransport := some fun _ => do
      let _ ← uniqAttempts.modifyGet fun k => (k + 1, k + 1)
      let (t, _) ← scriptedTransport [some startupOkBytes, some (errorResponseBytes "23505" "duplicate")]
      return .ok t
  })
  try
    match ← pool2.withRetry 4 0 (execSimple "INSERT") with
    | .error err => check (err.sqlState? == some "23505") "unexpected error for 23505"
    | .ok _ => throw (IO.userError "23505 unexpectedly succeeded")
    check ((← uniqAttempts.get) == 1) "non-retryable 23505 was retried"
  finally
    pool2.close

private def checkRollbackPoisoningAndEviction : IO Unit := do
  -- First connection: Startup OK -> BEGIN OK -> query fails (23505) -> ROLLBACK fails (transport error)
  let dialCount ← IO.mkRef 0
  let pool ← expect (← Pool.new {
    conn := {}
    maxConnections := 1
    makeTransport := some fun _ => do
      let dial ← dialCount.modifyGet fun k => (k + 1, k + 1)
      if dial == 1 then
        let step ← IO.mkRef 0
        let writes ← IO.mkRef (#[] : Array ByteArray)
        let pending ← IO.mkRef [some startupOkBytes]
        let t : Transport := {
          send := fun bytes => do
            writes.modify (·.push bytes)
            let s ← step.modifyGet fun k => (k + 1, k + 1)
            -- s=1: StartupMessage (reply already queued)
            -- s=2: BEGIN -> reply CommandComplete("BEGIN", 'T')
            -- s=3: failing SQL -> reply ErrorResponse(23505, 'E')
            -- s=4: ROLLBACK -> fail!
            if s == 2 then
              pending.modify (· ++ [some (cmdCompleteBytes "BEGIN" 0x54)])
              return .ok ()
            else if s == 3 then
              pending.modify (· ++ [some (errorResponseBytes "23505" "duplicate" 0x45)])
              return .ok ()
            else if s == 4 then
              return .error (.transport "injected rollback failure")
            else
              return .ok ()
          recv := fun _ =>
            pending.modifyGet fun
              | h :: tail => (.ok h, tail)
              | [] => (.ok none, [])
          waitReadable := do
            pending.modifyGet fun
              | [] => (.ok false, [])
              | xs => (.ok true, xs)
          waitReadableTimeout := fun _ => do
            pending.modifyGet fun
              | [] => (.ok false, [])
              | xs => (.ok true, xs)
          cancelRecv := pure ()
          close := pure ()
        }
        return .ok t
      else
        let (t, _) ← scriptedTransport [some startupOkBytes, some (cmdCompleteBytes "SELECT 1")]
        return .ok t
  })
  try
    -- Direct connection poisoning check
    let direct ← expect (← pool.openDedicated)
    try
      match ← direct.withTransaction (execSimple "INSERT") with
      | .error (.poisoned _) => pure ()
      | other => throw (IO.userError s!"expected .poisoned on rollback failure, got {repr other}")
      check (← direct.isPoisoned) "connection was not marked poisoned after rollback failure"
      check (!(← direct.isHealthy)) "poisoned connection reported healthy"
      match ← direct.execSimple "SELECT 1" with
      | .error (.poisoned _) => pure ()
      | other => throw (IO.userError s!"poisoned connection allowed subsequent query: {repr other}")
    finally
      direct.close

    -- Reset dialCount to test pooled eviction
    dialCount.set 0
    match ← pool.withTransaction (execSimple "INSERT") with
    | .error (.poisoned _) => pure ()
    | other => throw (IO.userError s!"expected pooled .poisoned on rollback failure, got {repr other}")
    check ((← pool.stats) == (0, 0)) s!"poisoned connection was not evicted from pool: {repr (← pool.stats)}"
    let tag ← expect (← pool.withConn (fun conn => ExceptT.mk do
      match ← conn.execSimple "SELECT 1" with
      | .ok res => return .ok res.commandTag
      | .error e => return .error e))
    check (tag == "SELECT 1") "fresh pooled connection failed after poisoned eviction"
    check ((← dialCount.get) == 2) s!"pool did not dial a fresh replacement (dials={← dialCount.get})"
  finally
    pool.close

namespace ChildFixture
open LeanDb hiding Conn
structure Tag where
  label : String
  deriving Repr, BEq, LeanDb.Inline

structure TaggedOrder where
  title : String
  tags : List Tag
  deriving Repr, BEq, LeanDb.Entity

schema% ChildSchema := TaggedOrder

instance : Ontology.HasTypeId TaggedOrder where
  typeId := { packageName := "tests", name := "TaggedOrder" }

instance : LeanDb.Model.Domain TaggedOrder where
  isEntity := true
  fields := [
    { name := "title", kind := .scalar },
    { name := "tags", kind := .value }
  ]

instance : LeanDb.Model.Entity TaggedOrder where
  recordRepresentation := {
    schema := .named { packageName := "tests", name := "TaggedOrder" } "1" (.record [])
    encode := fun _ => .null
    decode := fun _ => .ok ⟨"", []⟩
  }
  entityOnly := rfl

def orderStorage : LeanDb.Native.EntityStorage ChildSchema TaggedOrder := {
  entity := inferInstance
  indexes := inferInstance
  unique := inferInstance
  foreignKey := inferInstance
  schema := inferInstance
  pack := inferInstance
  referencedBy := inferInstance
  sourceUnique := LeanDb.Unique.identity
}
end ChildFixture

private def checkChildTableUpdateSql : IO Unit := do
  -- Drive `EntityStorage.updateTracked` on an entity with `Entity.children` via a
  -- scripted transport and verify child-table DELETE + INSERT SQL are emitted when
  -- only the child list changes.
  let sqls ← IO.mkRef (#[] : Array String)
  let pending ← IO.mkRef [some startupOkBytes]
  let makeRow (idVal : String) (titleVal : String) : ByteArray :=
    let f0 := "id".toUTF8.push 0 ++ ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 8, 0xFF, 0xFF, 0xFF, 0xFF, 0, 0]⟩
    let f1 := "title".toUTF8.push 0 ++ ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0, 0]⟩
    let rowDesc := pgFrame 0x54 (⟨#[0, 2]⟩ ++ f0 ++ f1)
    let idBs := idVal.toUTF8
    let titleBs := titleVal.toUTF8
    let col0 := ByteArray.mk #[0, 0, 0, idBs.size.toUInt8] ++ idBs
    let col1 := ByteArray.mk #[0, 0, 0, titleBs.size.toUInt8] ++ titleBs
    let dataRow := pgFrame 0x44 (⟨#[0, 2]⟩ ++ col0 ++ col1)
    pgFrame 0x31 ByteArray.empty ++ pgFrame 0x32 ByteArray.empty ++ rowDesc ++ dataRow ++ cmdCompleteBytes "SELECT 1" 0x54
  let makeChildRow (pos : String) (lbl : String) : ByteArray :=
    let f0 := "position".toUTF8.push 0 ++ ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 8, 0xFF, 0xFF, 0xFF, 0xFF, 0, 0]⟩
    let f1 := "label".toUTF8.push 0 ++ ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0, 0]⟩
    let rowDesc := pgFrame 0x54 (⟨#[0, 2]⟩ ++ f0 ++ f1)
    let pBs := pos.toUTF8
    let lBs := lbl.toUTF8
    let col0 := ByteArray.mk #[0, 0, 0, pBs.size.toUInt8] ++ pBs
    let col1 := ByteArray.mk #[0, 0, 0, lBs.size.toUInt8] ++ lBs
    let dataRow := pgFrame 0x44 (⟨#[0, 2]⟩ ++ col0 ++ col1)
    pgFrame 0x31 ByteArray.empty ++ pgFrame 0x32 ByteArray.empty ++ rowDesc ++ dataRow ++ cmdCompleteBytes "SELECT 1" 0x54
  let extractSql (bytes : ByteArray) : Option String := Id.run do
    if bytes.size > 5 && bytes.get! 0 == 0x50 then -- 'P' Parse
      let mut i := 5
      while i < bytes.size && bytes.get! i != 0 do i := i + 1
      let start := i + 1
      let mut j := start
      while j < bytes.size && bytes.get! j != 0 do j := j + 1
      return String.fromUTF8? (bytes.extract start j)
    else return none
  let step ← IO.mkRef 0
  let t : Transport := {
    send := fun bytes => do
      if let some s := extractSql bytes then sqls.modify (·.push s)
      let k ← step.modifyGet fun n => (n + 1, n + 1)
      let reply := match k with
        | 1 => none -- Startup already queued
        | 2 => some (cmdCompleteBytes "BEGIN" 0x54)
        | 3 => some (makeRow "1" "alpha")
        | 4 => some (makeChildRow "0" "old-tag")
        | 5 => some (cmdCompleteBytes "SAVEPOINT" 0x54)
        | 6 => some (cmdCompleteBytes "DELETE 1" 0x54)
        | 7 => some (cmdCompleteBytes "INSERT 0 1" 0x54)
        | 8 => some (cmdCompleteBytes "RELEASE" 0x54)
        | 9 => some (cmdCompleteBytes "COMMIT" 0x49)
        | _ => some (cmdCompleteBytes "OK" 0x49)
      if let some r := reply then pending.modify (· ++ [some r])
      return .ok ()
    recv := fun _ => pending.modifyGet fun | h :: tail => (.ok h, tail) | [] => (.ok none, [])
    waitReadable := pending.modifyGet fun | [] => (.ok false, []) | xs => (.ok true, xs)
    waitReadableTimeout := fun _ => pending.modifyGet fun | [] => (.ok false, []) | xs => (.ok true, xs)
    cancelRecv := pure ()
    close := pure ()
  }
  let conn ← expect (← Conn.connectWith {} t)
  try
    let ref ← (Ontology.Ref.parse (T := ChildFixture.TaggedOrder) "1").toOption.getDM
      (throw (IO.userError "bad ref"))
    let row : LeanDb.Model.Row LeanDb.Model.OpScope ChildFixture.TaggedOrder :=
      LeanDb.Model.Trusted.row ref ⟨"alpha", [⟨"old-tag"⟩]⟩
    let patch := LeanDb.Model.Change.replace
      ({ title := "alpha", tags := [⟨"new-tag"⟩] } : ChildFixture.TaggedOrder)
    let res ← expect (← PgM.run conn (withTransaction
      ((EntityStorage.updateTracked (C := Empty) ChildFixture.orderStorage row patch []).run)))
    match res with
    | .ok (.ok true) => pure ()
    | other => throw (IO.userError s!"child updateTracked failed: {repr other}")
    let emitted ← sqls.get
    check (emitted.any (fun s => s.startsWith "DELETE FROM \"tagged_order_tags\""))
      s!"missing child DELETE in {repr emitted}"
    check (emitted.any (fun s => s.startsWith "INSERT INTO \"tagged_order_tags\""))
      s!"missing child INSERT in {repr emitted}"
  finally
    conn.close

def run : IO Unit := do
  check (Crypto.sha256Hex "abc".toUTF8 ==
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") "SHA-256 vector"
  check (Crypto.md5Hex "abc".toUTF8 == "900150983cd24fb0d6963f7d28e17f72") "MD5 vector"
  let key := Crypto.pbkdf2HmacSha256 "password".toUTF8 "salt".toUTF8 2 32
  check (Crypto.toHex key == "ae4d0c95af6b46d32d0adff928f06dd02a303f8ef3c251dfd6e2d85a95474c43")
    "PBKDF2-HMAC-SHA-256 vector"
  let config ← expect (ConnConfig.parseUrl "postgresql://someone:p%40ss@[::1]:54329/example?sslmode=disable")
  check (config.host == "::1" && config.port == 54329 && config.password == "p@ss") "URL parsing"
  check (((reprStr config).splitOn "p@ss").length == 1) "configuration repr exposed the password"
  match ConnConfig.parseUrl "postgresql://u:sensitive%XX@localhost/database" with
  | .ok _ => throw (IO.userError "an invalid percent escape was accepted")
  | .error err =>
      check ((err.message.splitOn "sensitive").length == 1) "URL error exposed the password"
  match ConnConfig.parseUrl "postgresql://127.0.0.1/?channel_binding=require" with
  | .error (.config _) => pure ()
  | _ => throw (IO.userError "unimplemented channel binding was silently ignored")

  let (transport, _) ← scriptedTransport [
    some ⟨#[0x43, 0, 0, 0, 13, 0x53, 0x45]⟩,
    none,
    some ⟨#[0x4C, 0x45, 0x43, 0x54, 0x20, 0x30, 0]⟩
  ]
  let wire ← WireConn.new transport
  let interrupted ← expect (← wire.readMessageWith transport.waitReadable)
  check interrupted.isNone "partial frame did not time out"
  match ← expect (← wire.readMessageWith transport.waitReadable) with
  | some (.commandComplete "SELECT 0") => pure ()
  | _ => throw (IO.userError "partial backend frame was lost after timeout")

  let (transport, writes) ← scriptedTransport [some ⟨#[0x52, 0, 0, 0, 8, 0, 0, 0, 3]⟩]
  match ← Conn.connectWith { password := "secret" } transport with
  | .error (.auth ..) =>
      check ((← writes.get).size == 1) "cleartext password was sent without opt-in"
  | _ => throw (IO.userError "cleartext authentication was not rejected")
  checkPoolShutdown
  checkRetryAndClassification
  checkRollbackPoisoningAndEviction
  checkChildTableUpdateSql

private def runValues (conn : Conn) : IO Unit := do
  let precise := Float.ofBits 0x3FD5555555555555
  let bytes : ByteArray := ⟨#[0, 92, 255]⟩
  let text := "bound '文字'"
  let result ← expect (← conn.queryOne? "SELECT $1::text, $2::bytea, $3::float8, $4::bool, $5::text"
    #[.text text, .bytea bytes, .float precise, .bool false, .null])
  let some row := result | throw (IO.userError "missing bound value row")
  check ((← expect (row.getAs (α := String) 0)) == text) "bound UTF-8 text round trip"
  check ((← expect (row.getAs (α := ByteArray) 1)) == bytes) "bound bytea round trip"
  check ((← expect (row.getAs (α := Float) 2)).toBits == precise.toBits) "bound float8 lost precision"
  check (!(← expect (row.getAs (α := Bool) 3))) "bound boolean round trip"
  check ((← expect (row.getAs (α := Option String) 4)).isNone) "bound NULL round trip"

private def runTransactions (conn : Conn) : IO Unit := do
  let _ ← expect (← conn.execSimple
    "CREATE TEMP TABLE driver_parent (id BIGINT PRIMARY KEY); CREATE TEMP TABLE driver_child (id BIGINT REFERENCES driver_parent)")
  let inserted ← expect (← conn.exec "INSERT INTO driver_parent VALUES ($1)" #[.int64 1])
  check (inserted == 1) "INSERT row count"
  expectState (← conn.exec "INSERT INTO driver_child VALUES ($1)" #[.int64 2]) "23503"
  let refused ← conn.readOnlyTransaction (ε := Unit) (α := Unit) do
    execUnit "CREATE TABLE driver_write_refusal (id BIGINT)"
    return .abort ()
  expectState refused "25006"
  let isolation ← expect (← conn.withReadOnlyTransaction (queryOne? "SHOW transaction_isolation"))
  let some row := isolation | throw (IO.userError "missing isolation setting")
  let level ← expect (row.getAs (α := String) 0)
  check (level == "repeatable read") "read-only transaction did not use repeatable read"

  let restored ← expect (← conn.withTransaction do
    let conflict ← withSavepoint (exec "INSERT INTO driver_parent VALUES ($1)" #[.int64 1])
    let inserted ← exec "INSERT INTO driver_parent VALUES ($1)" #[.int64 2]
    return (conflict, inserted))
  expectState restored.1 "23505"
  check (restored.2 == 1) "savepoint did not restore the enclosing transaction"

  let result ← conn.withTransaction (fun active => ExceptT.mk do
    let _ ← active.exec "INSERT INTO driver_parent VALUES ($1)" #[.int64 3]
    let _ ← active.exec "INSERT INTO driver_parent VALUES ($1)" #[.int64 1]
    return .ok ())
  expectState result "25P02"
  let leaked ← expect (← conn.queryOne? "SELECT id FROM driver_parent WHERE id = $1" #[.int64 3])
  check leaked.isNone "failed transaction committed data"

private def runNotifications (sender listener : Conn) : IO Unit := do
  let channel := s!"leandb_driver_{listener.backendPid}"
  let _ ← expect (← listener.execSimple s!"LISTEN {channel}")
  let timeout ← expect (← listener.waitNotificationTimeout 30)
  check timeout.isNone "unexpected notification before publish"
  let _ ← expect (← sender.exec "SELECT pg_notify($1, $2)" #[.text channel, .text "driver probe"])
  let note ← expect (← listener.waitNotificationTimeout 2000)
  check (note.map (fun n => (n.channel, n.payload)) == some (channel, "driver probe"))
    "listener did not receive the notification after a timeout"

def runLive (url : String) : IO Unit := do
  let pool ← expect (← Pool.newFromUrl url 1 1)
  try
    let listener ← expect (← pool.openDedicated)
    try
      let result ← pool.withConn (fun conn => ExceptT.mk do
        runValues conn
        runTransactions conn
        runNotifications conn listener
        return .ok ())
      expect result
    finally
      listener.close
  finally
    pool.close

end TestsPostgres.Driver
