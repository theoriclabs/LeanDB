import LeanDb.Postgres
import TestsModel.Concurrency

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

  let tasks ← [[one, two], [two, one, two]].mapM fun ids => IO.asTask (prio := .dedicated) do
    let result ← expect (← pool.withConn
      (LeanDb.Postgres.runCommand (s := QueueSchema) (lock.withResources lock.Requirements.infer ids)))
    storageResult result
  for task in tasks do
    check ((← IO.ofExcept (← IO.wait task)) == [1, 2]) "opposing lock requests did not return sorted distinct rows"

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
        claiming pool
        notifications pool s!"Leandb:Queue:{schema}"
      finally
        pool.close
    finally
      expect (← admin.execUnit s!"DROP SCHEMA {name} CASCADE")
  finally
    admin.close

end TestsPostgres.Concurrency
