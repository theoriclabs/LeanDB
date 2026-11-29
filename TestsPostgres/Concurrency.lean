import LeanDb.Postgres
import TestsModel.Concurrency
import TestsPostgres.Driver

namespace TestsPostgres.Concurrency

open LeanDb.Model
open LeanDb.Postgres
open ModelConcurrency (QueueItem QueueSchema)

private def seed : DB Unit := do
  for index in [1:17] do
    discard <| QueueItem.insert ⟨none, index⟩

private def takeNext : DB (Option Nat) := do
  let item ← DB.claimAndUpdate QueueItem.statePath none fun item => { item with state := some "claimed" }
  return item.map (·.marker)

private def lock (ids : List (Ref QueueItem)) : DB (List Nat) := do
  let items ← DB.lockRows (T := QueueItem) ids
  return items.map (·.marker)

private def notifyBoth (channel : String) (reject : Bool) : DB String := do
  let inserted ← QueueItem.insert ⟨some "claimed", if reject then 101 else 102⟩
  DB.notify channel "ready"
  DB.notify channel "ready"
  if reject then DB.notify "" "invalid channel"
  return inserted.key

private def markers : Query (List Nat) := do
  return (← QueueItem.select).map (·.marker)

derive_requirements seed, takeNext, lock, notifyBoth, markers

private def expect [ToString ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error err => throw (IO.userError (toString err))

private def storageResult (result : Except LeanDb.Native.StorageFault α) : IO α :=
  match result with
  | .ok value => pure value
  | .error err => throw (IO.userError (reprStr err))

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def takeOn (pool : Pool) : IO (Option Nat) := do
  let result ← expect (← pool.withConn
    (LeanDb.Postgres.runCommand (s := QueueSchema) (takeNext.withResources takeNext.Requirements.infer)))
  storageResult result

private def locking (pool : Pool) : IO Unit := do
  let one ← (Ontology.Ref.parse (T := QueueItem) "1").toOption.getDM (throw (IO.userError "fixture ref 1"))
  let two ← (Ontology.Ref.parse (T := QueueItem) "2").toOption.getDM (throw (IO.userError "fixture ref 2"))
  let lockOn := fun (conn : Conn) (ids : List (Ref QueueItem)) =>
    PgM.run conn (LeanDb.Postgres.runCommand (s := QueueSchema) (lock.withResources lock.Requirements.infer ids))
  let keeper ← expect (← pool.openDedicated)
  try
    let skipped ← expect (← keeper.transaction (ε := Unit) do
      let locked ← lockOn keeper [one]
      match locked with
      | .ok (.ok [1]) => pure ()
      | _ => throw (.protocol "could not lock the first queue row")
      let result ← takeOn pool
      return .commit result)
    check (skipped.toOption == some (some 2)) "a claim did not skip the locked first row"
  finally
    keeper.close

  -- Barrier-synchronized opposing lockRows contention: both workers arrive at the
  -- barrier before calling `lockRows [one, two]` vs `[two, one, two]`.
  let arrived ← IO.mkRef 0
  let gate ← IO.Promise.new
  let tasks ← [[one, two], [two, one, two]].mapM fun ids => IO.asTask (prio := .dedicated) do
    let count ← arrived.modifyGet fun n => (n + 1, n + 1)
    if count == 2 then gate.resolve ()
    else let _ ← IO.wait gate.result?
    let result ← expect (← pool.withConn
      (LeanDb.Postgres.runCommand (s := QueueSchema) (lock.withResources lock.Requirements.infer ids)))
    storageResult result
  for task in tasks do
    check ((← IO.ofExcept (← IO.wait task)) == [1, 2]) "opposing lock requests did not return sorted distinct rows"

private def serializationAndDeadlockRetry (pool : Pool) : IO Unit := do
  -- Setup a tiny table for live 40001 (SERIALIZABLE write skew) and 40P01 (deadlock) tests
  expect (← pool.withConn (execUnit
    "CREATE TABLE retry_probe (id INT PRIMARY KEY, grp INT NOT NULL, val INT NOT NULL)"))
  expect (← pool.withConn (execUnit
    "INSERT INTO retry_probe VALUES (1, 1, 10), (2, 2, 20)"))

  -- 1. Live 40001 (serialization_failure): two SERIALIZABLE transactions read each other's
  -- group and insert into their own group; PostgreSQL raises 40001 on one, and Pool.withRetry
  -- retries it cleanly.
  let serArrived ← IO.mkRef 0
  let serGate ← IO.Promise.new
  let serSaw40001 ← IO.mkRef false
  let runSerWorker (myGrp otherGrp : Int64) := IO.asTask (prio := .dedicated) do
    let attempts ← IO.mkRef 0
    pool.withRetry 5 10 do
      let attempt ← attempts.modifyGet fun n => (n + 1, n + 1)
      let res ← PgM.run (← read) (withTransaction do
        execUnit "SET TRANSACTION ISOLATION LEVEL SERIALIZABLE"
        let _ ← query s!"SELECT SUM(val) FROM retry_probe WHERE grp = {otherGrp}"
        if attempt == 1 then
          let n ← serArrived.modifyGet fun k => (k + 1, k + 1)
          if n == 2 then serGate.resolve ()
          else let _ ← IO.wait serGate.result?
        execUnit s!"INSERT INTO retry_probe VALUES ({100 + myGrp * 10 + attempt}, {myGrp}, 1)")
      match res with
      | .ok () => pure ()
      | .error e =>
          if e.isSerializationFailure then serSaw40001.set true
          throw e
  let s1 ← runSerWorker 1 2
  let s2 ← runSerWorker 2 1
  expect (← IO.ofExcept (← IO.wait s1))
  expect (← IO.ofExcept (← IO.wait s2))
  check (← serSaw40001.get) "live SERIALIZABLE write-skew test did not trigger SQLSTATE 40001"

  -- 2. Live 40P01 (deadlock_detected): two concurrent transactions lock row 1->2 vs 2->1
  -- across a barrier; PostgreSQL aborts one with 40P01, and Pool.withRetry retries cleanly.
  let dlArrived ← IO.mkRef 0
  let dlGate ← IO.Promise.new
  let dlSaw40P01 ← IO.mkRef false
  let runDlWorker (firstId secondId : Int64) := IO.asTask (prio := .dedicated) do
    let attempts ← IO.mkRef 0
    pool.withRetry 5 10 do
      let attempt ← attempts.modifyGet fun n => (n + 1, n + 1)
      let res ← PgM.run (← read) (withTransaction do
        execUnit s!"UPDATE retry_probe SET val = val + 1 WHERE id = {firstId}"
        if attempt == 1 then
          let n ← dlArrived.modifyGet fun k => (k + 1, k + 1)
          if n == 2 then dlGate.resolve ()
          else let _ ← IO.wait dlGate.result?
        execUnit s!"UPDATE retry_probe SET val = val + 1 WHERE id = {secondId}")
      match res with
      | .ok () => pure ()
      | .error e =>
          if e.isDeadlockDetected then dlSaw40P01.set true
          throw e
  let d1 ← runDlWorker 1 2
  let d2 ← runDlWorker 2 1
  expect (← IO.ofExcept (← IO.wait d1))
  expect (← IO.ofExcept (← IO.wait d2))
  check (← dlSaw40P01.get) "live opposing row-update test did not trigger SQLSTATE 40P01"

private def childTableUpdateParity (config : PoolConfig) (admin : Conn) : IO Unit := do
  let schema := s!"leandb_child_parity_{← IO.monoNanosNow}"
  let name := LeanDb.quoteIdent schema
  expect (← admin.execUnit s!"CREATE SCHEMA {name}")
  try
    let pool ← expect (← Pool.new { config with conn := { config.conn with searchPath := some schema } })
    try
      let specs := LeanDb.IsSchema.specs TestsPostgres.Driver.ChildFixture.ChildSchema
      expect (← pool.withConn (verify specs))
      let storage := TestsPostgres.Driver.ChildFixture.orderStorage
      let ref ← expect (← pool.withConn (withTransaction do
        match ← (EntityStorage.insert storage (C := Empty)
            ⟨"order-1", [⟨"initial"⟩, ⟨"urgent"⟩]⟩ []).run with
        | .ok (.ok r) => return r
        | .ok (.error e) => nomatch e
        | .error f => throw (.protocol (reprStr f))))
      let found1 ← expect (← pool.withConn (withReadOnlyTransaction do
        match ← (EntityStorage.find (Scope := LeanDb.Model.OpScope) storage ref).run with
        | .ok r => return r
        | .error f => throw (.protocol (reprStr f))))
      let some row1 := found1 | throw (IO.userError "inserted TaggedOrder not found")
      check (row1.value == ⟨"order-1", [⟨"initial"⟩, ⟨"urgent"⟩]⟩) "child insert round trip mismatch"

      -- Child-only update (parent column unchanged)
      let changedOnlyChild ← expect (← pool.withConn (withTransaction do
        let patch := LeanDb.Model.Change.replace
          ({ title := "order-1", tags := [⟨"updated-only"⟩] } : TestsPostgres.Driver.ChildFixture.TaggedOrder)
        match ← (EntityStorage.updateTracked storage (C := Empty) row1 patch []).run with
        | .ok (.ok b) => return b
        | .ok (.error e) => nomatch e
        | .error f => throw (.protocol (reprStr f))))
      check changedOnlyChild "child-only update reported no changes"
      let found2 ← expect (← pool.withConn (withReadOnlyTransaction do
        match ← (EntityStorage.find (Scope := LeanDb.Model.OpScope) storage ref).run with
        | .ok r => return r
        | .error f => throw (.protocol (reprStr f))))
      let some row2 := found2 | throw (IO.userError "updated TaggedOrder not found")
      check (row2.value == ⟨"order-1", [⟨"updated-only"⟩]⟩)
        s!"child-only update dropped child changes: {repr row2.value}"

      -- No-op update (neither parent nor child list changed)
      let noopChanged ← expect (← pool.withConn (withTransaction do
        let patch := LeanDb.Model.Change.replace
          ({ title := "order-1", tags := [⟨"updated-only"⟩] } : TestsPostgres.Driver.ChildFixture.TaggedOrder)
        match ← (EntityStorage.updateTracked storage (C := Empty) row2 patch []).run with
        | .ok (.ok b) => return b
        | .ok (.error e) => nomatch e
        | .error f => throw (.protocol (reprStr f))))
      check (!noopChanged) "no-op child update unexpectedly reported changes"
    finally
      pool.close
  finally
    expect (← admin.execUnit s!"DROP SCHEMA {name} CASCADE")

private def claiming (pool : Pool) : IO Unit := do
  let tasks ← (List.range 20).mapM fun _ => IO.asTask (prio := .dedicated) (takeOn pool)
  let mut claimed := [2]
  for task in tasks do
    if let some marker ← IO.ofExcept (← IO.wait task) then
      claimed := marker :: claimed
  check (claimed.mergeSort (· ≤ ·) == List.range' 1 16) "parallel claims skipped or returned duplicate jobs"
  check (← (·.isNone) <$> takeOn pool) "completed jobs remained claimable"

private def notifications (pool : Pool) (channel : String) : IO Unit := do
  let sub ← expect (← pool.listen channel)
  try
    let notify := fun reject => pool.withConn (LeanDb.Postgres.runCommand (s := QueueSchema)
      (notifyBoth.withResources notifyBoth.Requirements.infer channel reject))
    let .error (.invalidNotification _) ← expect (← notify true)
      | throw (IO.userError "notification should roll back")
    check (← (·.isNone) <$> sub.recvTimeout 50) "aborted notification was delivered"
    let committed ← storageResult (← expect (← notify false))
    check (committed == "18") "PostgreSQL identity did not advance past the rolled-back insert"
    let values ← storageResult (← expect (← pool.withConn (LeanDb.Postgres.runQuery (s := QueueSchema)
      (markers.withResources markers.Requirements.infer))))
    check (values == List.range' 1 16 ++ [102]) "the aborted command left data behind"
    check ((← sub.recvTimeout 2000) == some ⟨channel, "ready"⟩)
      "committed notification was not delivered"
    check (← (·.isNone) <$> sub.recvTimeout 50) "duplicate notification was delivered"
  finally
    sub.close

def runLive (url : String) : IO Unit := do
  let config ← expect (PoolConfig.ofUrl url 8)
  let admin ← expect (← Conn.connect config.conn)
  let schema := s!"leandb_queue_{← IO.monoNanosNow}"
  let name := LeanDb.quoteIdent schema
  try
    expect (← admin.execUnit s!"CREATE SCHEMA {name}")
    try
      let pool ← expect (← Pool.new { config with conn := { config.conn with searchPath := some schema } })
      try
        expect (← pool.withConn (verify (LeanDb.IsSchema.specs QueueSchema)))
        storageResult (← expect (← pool.withConn (LeanDb.Postgres.runCommand (s := QueueSchema)
          (seed.withResources seed.Requirements.infer))))
        locking pool
        serializationAndDeadlockRetry pool
        claiming pool
        notifications pool s!"Leandb:Queue:{schema}"
      finally
        pool.close
      childTableUpdateParity config admin
    finally
      expect (← admin.execUnit s!"DROP SCHEMA {name} CASCADE")
  finally
    admin.close

end TestsPostgres.Concurrency
