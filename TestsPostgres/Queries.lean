import LeanDb.Postgres
import TestsModel.Queries

namespace TestsPostgres.Queries

open LeanDb.Model (HasEntityResource ColFilter OrderSpec)
open LeanDb.Native (EntityStorage storageResources)
open LeanDb.Postgres
open ModelQueries

private def expect [ToString E] (result : Except E A) : IO A :=
  result.mapError (fun err => IO.userError (toString err)) |> IO.ofExcept

private def expectStorage (result : Except LeanDb.Native.StorageFault A) : IO A :=
  result.mapError (fun fault => IO.userError (reprStr fault)) |> IO.ofExcept

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private abbrev storage : EntityStorage QuerySchema Job :=
  HasEntityResource.witness (family := storageResources QuerySchema) (T := Job)

private def renderQueries : Except String Unit := do
  let needle := "%_\\' OR 1=1"
  let filters : List (ColFilter (storageResources QuerySchema) storage) :=
    [.on Job.priorityPath (.ne none), .on Job.labelPath (.ilikeContains needle)]
  let order : OrderSpec (storageResources QuerySchema) storage := .byColumn Job.priorityPath .desc
  let filters ← LeanDb.Native.ModelQuery.filters filters
  let window ← LeanDb.Native.ModelQuery.page order (LeanDb.Model.maxPageLimit + 20) (some missingCursor)
  let (pg, args) := (LeanDb.ColumnQuery.Read.page window).render filters .postgres
  unless pg.contains "\"priority\" IS NOT NULL" &&
      pg.contains "pg_catalog.strpos(pg_catalog.lower(" &&
      pg.contains "(\"priority\", id) < ($2, $3)" &&
      pg.endsWith "ORDER BY \"priority\" DESC NULLS LAST, id DESC LIMIT $4" &&
      !(pg.contains needle) &&
      args == #[.text needle.toLower, .int 8, .int 8, .int 501] do
    throw s!"unexpected PostgreSQL page statement {pg} with {repr args}"
  let (sqlite, sqliteArgs) := (LeanDb.ColumnQuery.Read.page window).render filters .sqlite
  unless sqlite.contains "instr(lower(\"label\"), ?) > 0" &&
      sqlite.contains "(\"priority\", id) < (?, ?)" &&
      sqlite.endsWith "ORDER BY \"priority\" DESC NULLS LAST, id DESC LIMIT ?" &&
      sqliteArgs == args do
    throw s!"unexpected SQLite page statement {sqlite} with {repr sqliteArgs}"
  let count := (LeanDb.ColumnQuery.Read.count (T := Job)).render filters .postgres
  let distinct := (LeanDb.ColumnQuery.Read.distinct Job.DbField.gpu).render filters .postgres
  unless count.1.startsWith "SELECT COUNT(*) FROM " &&
      distinct.1.startsWith "SELECT DISTINCT \"gpu\" FROM " &&
      count.2 == #[.text needle.toLower] && distinct.2 == count.2 do
    throw s!"unexpected PostgreSQL aggregate statements: {count.1} / {distinct.1}"

def runOffline : IO Unit := expect renderQueries

def runLive (url : String) : IO Unit := do
  let (past, future) ← times
  let config ← expect (PoolConfig.ofUrl url 1)
  let admin ← expect (← Conn.connect config.conn)
  let schema := s!"leandb_queries_{← IO.monoNanosNow}"
  let name := LeanDb.quoteIdent schema
  try
    expect (← admin.execUnit s!"CREATE SCHEMA {name}")
    try
      let pool ← expect (← Pool.new { config with conn := { config.conn with searchPath := some schema } })
      try
        expect (← pool.withConn (verify (LeanDb.IsSchema.specs QuerySchema)))
        let seeded ← expect (← pool.withConn (runCommand (s := QuerySchema)
          (seed.withResources seed.Requirements.infer past future))) >>= expectStorage
        check (seeded == 7) "PostgreSQL command query saw the wrong count"
        let report ← expect (← pool.withConn (runQuery (s := QuerySchema)
          (workload.withResources workload.Requirements.infer future))) >>= expectStorage
        checkReport "PostgreSQL" report
        let resumed ← expect (← pool.withConn (runQuery (s := QuerySchema)
          (resume.withResources resume.Requirements.infer missingCursor))) >>= expectStorage
        check (resumed == expectedResume) "PostgreSQL skipped the wrong cursor rows"
        for bad in badCursors do
          let .error (.invalidQuery _) ← expect (← pool.withConn (runQuery (s := QuerySchema)
            (resume.withResources resume.Requirements.infer bad)))
            | throw (IO.userError "PostgreSQL accepted an invalid cursor")
        let .error (.invalidQuery _) ← expect (← pool.withConn (runQuery (s := QuerySchema)
          (oversizedPredicate.withResources oversizedPredicate.Requirements.infer)))
          | throw (IO.userError "PostgreSQL accepted an out-of-range integer")
      finally
        pool.close
    finally
      expect (← admin.execUnit s!"DROP SCHEMA {name} CASCADE")
  finally
    admin.close

end TestsPostgres.Queries
