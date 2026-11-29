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
