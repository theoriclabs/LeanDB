import TestsPostgres.Concurrency
import TestsPostgres.Driver
import TestsPostgres.Migrations

def main : IO Unit := do
  TestsPostgres.Driver.run
  if let some url ← IO.getEnv "LEANDB_PG_URL" then
    TestsPostgres.Driver.runLive url
    IO.println "LeanDb.Postgres driver integration passed"
    TestsPostgres.Migrations.runLive url
    TestsPostgres.Concurrency.runLive url
    IO.println "LeanDb.Postgres integration tests passed"
  else
    IO.println "LeanDb.Postgres driver tests passed (set LEANDB_PG_URL for live tests)"
