import LeanDb.Postgres

namespace FixturePrecompiled.Postgres
open LeanDb.Model

structure Job where
  title : Title
  deriving Entity

native_schema% JobSchema := Job

def listTitles : Query (List Title) := do
  return (← Job.select).map (·.title)

derive_requirements listTitles

def verify (pool : LeanDb.Postgres.Pool) :
    IO (Except LeanDb.Postgres.PgError Unit) :=
  pool.withConn (LeanDb.Postgres.verify (LeanDb.IsSchema.specs JobSchema))

def run (pool : LeanDb.Postgres.Pool) :
    IO (Except LeanDb.DbFault (Except LeanDb.Native.StorageFault (List Title))) :=
  LeanDb.Postgres.runQueryOn (s := JobSchema) pool (listTitles.withResources listTitles.Requirements.infer)

end FixturePrecompiled.Postgres
