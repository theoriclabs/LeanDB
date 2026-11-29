import LeanDb.Postgres
import TestsModel.Revisions

namespace TestsPostgres.Revisions
open LeanDb.Model LeanDb.Postgres
open TestsModel.Revisions

private def check (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

private def storageResult (result : Except LeanDb.Native.StorageFault α) : IO α :=
  IO.ofExcept (result.mapError reprStr)

private def querySnapshot (pool : Pool) : IO Snapshot := do
  storageResult (← IO.ofExcept (← pool.withConn (runQuery (s := RevisionSchema)
    (snapshot.withResources snapshot.Requirements.infer))))

private def checkNoEvents (sample child : Subscription) : IO Unit := do
  check ((← sample.recvTimeout 75).isNone && (← child.recvTimeout 75).isNone)
    "unexpected PostgreSQL entity invalidation"

private def seedInOuterTransaction (writer : Conn) (reader : Pool)
    (sample child : Subscription) (commit : Bool) : IO Unit := do
  let result ← IO.ofExcept (← writer.transaction (ε := Unit) do
    let .ok true ← runCommand (s := RevisionSchema) (seed.withResources seed.Requirements.infer)
      | throw (.protocol "PostgreSQL revision fixture seed failed")
    check ((← querySnapshot reader) == (0, 0, [], 0)) "uncommitted revisions or rows reached another connection"
    checkNoEvents sample child
    return if commit then .commit () else .abort ())
  check (result.isOk == commit) "unexpected PostgreSQL outer transaction outcome"

private def checkOrder (pool : Pool) : IO Unit := do
  let table := LeanDb.quoteIdent (LeanDb.Entity.tableName Sample)
  let ordered ← IO.ofExcept (← pool.withConn do
    let rows ← query s!"SELECT amount, pg_catalog.pg_typeof(amount)::text FROM {table} ORDER BY amount"
    rows.toList.mapM fun row => do
      let sqlType : String ← row.getAs 1
      unless sqlType == "bigint" do throw (.decode "amount" "ScaledInt is not BIGINT")
      row.getAs (α := Int) 0)
  check (ordered == sortedRaw) "PostgreSQL ScaledInt did not sort numerically"

private def concurrent (pool : Pool) (sample child : Subscription) (schema : String) : IO Unit := do
  let tasks ← [("parallel-a", true), ("parallel-b", false)].mapM fun (label, childFirst) =>
    IO.asTask (prio := .dedicated) do
      storageResult (← IO.ofExcept (← pool.withConn do
        execUnit "SET statement_timeout = '5s'"
        try
          runCommand (s := RevisionSchema) (insertPair.withResources insertPair.Requirements.infer label childFirst)
        finally
          execUnit "RESET statement_timeout"))
  for task in tasks do
    check (← IO.ofExcept (← IO.wait task)) "PostgreSQL concurrent revision write failed"
  expectNotice sample sampleEntity 6 (some schema)
  expectNotice sample sampleEntity 7 (some schema)
  expectNotice child childEntity 3 (some schema)
  expectNotice child childEntity 4 (some schema)
  let (sampleRevision, childRevision, _, childCount) ← querySnapshot pool
  check (sampleRevision == 7 && childRevision == 4 && childCount == 2) "PostgreSQL lost a concurrent revision"

private def test (pool : Pool) (schema : String) : IO Unit := do
  let writer ← IO.ofExcept (← pool.openDedicated)
  let feed ← IO.ofExcept (← pool.openInvalidationFeed)
  let sample ← feed.subscribe [sampleEntity]
  let child ← feed.subscribe [childEntity]
  try
    let foreignEvent : Invalidation := ⟨sampleEntity, 100, some (schema ++ "_other")⟩
    pool.asNotifier.publish Invalidation.transportChannel foreignEvent.encode
    checkNoEvents sample child
    seedInOuterTransaction writer pool sample child false
    check ((← querySnapshot pool) == (0, 0, [], 0)) "rolled-back PostgreSQL revisions were persisted"
    checkNoEvents sample child
    seedInOuterTransaction writer pool sample child true
    expectNotice sample sampleEntity 1 (some schema)
    expectNotice child childEntity 1 (some schema)
    check ((← querySnapshot pool) == (1, 1, initialRows, 1)) "PostgreSQL committed revisions were not visible"
    checkOrder pool
    for (step, expected, notices) in scenarios do
      let result ← IO.ofExcept (← pool.withConn (runCommand (s := RevisionSchema)
        (edit.withResources edit.Requirements.infer step)))
      match step, result with
      | .reject, .error (.invalidNotification _) => pure ()
      | _, .ok true => pure ()
      | _, _ => throw (IO.userError s!"PostgreSQL revision command failed {repr step}")
      check ((← querySnapshot pool) == expected) "PostgreSQL revision snapshot"
      for (entity, revision) in notices do
        expectNotice (if entity == sampleEntity then sample else child) entity revision (some schema)
      checkNoEvents sample child
    concurrent pool sample child schema
  finally
    sample.close
    child.close
    feed.close
    writer.close

def runLive (url : String) : IO Unit := do
  let config ← IO.ofExcept (PoolConfig.ofUrl url 4)
  let admin ← IO.ofExcept (← Conn.connect config.conn)
  let schema := s!"leandb_revisions_{← IO.monoNanosNow}"
  let quoted := LeanDb.quoteIdent schema
  try
    IO.ofExcept (← admin.execUnit s!"CREATE SCHEMA {quoted}")
    try
      let pool ← IO.ofExcept (← Pool.new { config with conn := { config.conn with searchPath := some schema } })
      try
        IO.ofExcept (← pool.withConn (verify (LeanDb.IsSchema.specs RevisionSchema)))
        test pool schema
      finally
        pool.close
      let reopened ← IO.ofExcept (← Pool.new { config with conn := { config.conn with searchPath := some schema } })
      try
        let (sampleRevision, childRevision, _, _) ← querySnapshot reopened
        check (sampleRevision == 7 && childRevision == 4) "PostgreSQL revisions were not durable"
      finally
        reopened.close
    finally
      IO.ofExcept (← admin.execUnit s!"DROP SCHEMA {quoted} CASCADE")
  finally
    admin.close

end TestsPostgres.Revisions
