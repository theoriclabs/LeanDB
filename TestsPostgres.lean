import TestsPostgres.Revisions
import TestsPostgres.Concurrency
import TestsPostgres.Driver
import TestsPostgres.Migrations
import TestsPostgres.Queries
import TestsPostgres.Tls
import TestsPostgres.Hardening
import TestsPostgres.MultiSchema
import TestsPostgres.Partitions

def main : IO Unit := do
  TestsPostgres.Driver.run
  TestsPostgres.Tls.run
  TestsPostgres.Hardening.run
  TestsPostgres.Queries.runOffline
  TestsPostgres.Partitions.runOffline
  if let some url ← IO.getEnv "LEANDB_PG_URL" then
    TestsPostgres.Driver.runLive url
    IO.println "LeanDb.Postgres driver integration passed"
    TestsPostgres.Revisions.runLive url
    TestsPostgres.Migrations.runLive url
    TestsPostgres.Concurrency.runLive url
    TestsPostgres.Queries.runLive url
    TestsPostgres.MultiSchema.runLive url
    TestsPostgres.Partitions.runLive url
    IO.println "LeanDb.Postgres integration tests passed"
  else
    IO.println "LeanDb.Postgres driver tests passed (set LEANDB_PG_URL for live tests)"
