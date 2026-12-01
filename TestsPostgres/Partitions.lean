import LeanDb.Postgres

/-! `partition%` on PostgreSQL (THE-281): each partition's tables live in the PostgreSQL schema
the partition names, verified and stamped in that schema; a `Ref` into the read-only partition
is a schema-qualified foreign key; one `search_path` over both partitions runs model programs
and multi-leg views across them. Offline checks always run; the live test needs
`LEANDB_PG_URL`. -/

namespace TestsPostgres.Partitions

open LeanDb.Model
open LeanDb.Postgres

partition% Evidence as "t281_benchmarks" (published := .readOnly)
partition% UserData as "t281_app"

namespace Evidence
structure Kernel where
  slug : String
  title : String
  deriving Entity
constraint Kernel.bySlug : unique slug
end Evidence

namespace UserData
structure Run where
  kernel : Ref Evidence.Kernel
  note : String
  deriving Entity
index Run.byNote : note
end UserData

open Evidence UserData

view% RunCard from Run where
  join := [k : Kernel on kernel]
  fields := [id, note, title := k.title, slug := k.slug]
  orderBy := [note]
  defaultOrder := .asc .note
  page := .cursor (defaultLimit := 10, maxLimit := 10, count := true)
  requireIndex := true

native_schema% PartitionSchema := Kernel, Run

private def seed : DB Nat := do
  let .ok a ← Kernel.insert { slug := "a", title := "Kernel A" } | return 0
  let .ok b ← Kernel.insert { slug := "b", title := "Kernel B" } | return 0
  discard <| Run.insert { kernel := b, note := "second" }
  discard <| Run.insert { kernel := a, note := "first" }
  return 2

derive_requirements seed, RunCard.query

private def check (pass : Bool) (message : String) : IO Unit :=
  unless pass do throw (IO.userError message)

private def expect [ToString ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error err => throw (IO.userError (toString err))

private def specs := LeanDb.IsSchema.specs PartitionSchema
private def partitions := PartitionSchema.partitionSchemas

def runOffline : IO Unit := do
  check (partitions == [("t281_benchmarks_kernel", "t281_benchmarks"), ("t281_app_run", "t281_app")])
    s!"partition table map {partitions}"
  let (bench, benchExternal) := Schema.partitionSpecs specs partitions (some "t281_benchmarks")
  let (app, appExternal) := Schema.partitionSpecs specs partitions (some "t281_app")
  check (bench.map (·.name) == ["t281_benchmarks_kernel"] && benchExternal.isEmpty) "benchmarks partition tables"
  check (app.map (·.name) == ["t281_app_run"] &&
    appExternal == [("t281_benchmarks_kernel", "t281_benchmarks")]) "app partition tables and external targets"
  check ((Schema.validate app).isOk == false && (Schema.validate app appExternal).isOk) "external FK targets validate"
  let some run := app.head? | throw (IO.userError "no app table")
  let some kernel := run.columns.find? (·.name == "kernel") | throw (IO.userError "no kernel column")
  check (Schema.fkDdl run.name kernel appExternal == some
    ("ALTER TABLE \"t281_app_run\" ADD CONSTRAINT \"fk_t281_app_run_kernel\" FOREIGN KEY (\"kernel\") " ++
      "REFERENCES \"t281_benchmarks\".\"t281_benchmarks_kernel\"(id) ON DELETE RESTRICT ON UPDATE RESTRICT"))
    s!"cross-partition FK DDL {Schema.fkDdl run.name kernel appExternal}"
  check (run.indexes.any (·.name == some "ix_t281_app_run_byNote")) "non-unique index in the app partition"

private def placement (admin : Conn) (table : String) : IO String := do
  let some row ← expect (← PgM.run admin (queryOne? ("SELECT n.nspname::text FROM pg_catalog.pg_class c " ++
      "JOIN pg_catalog.pg_namespace n ON n.oid = c.relnamespace WHERE c.relname = $1") #[.text table]))
    | throw (IO.userError s!"table {table} was not created")
  expect (row.getAs (α := String) 0)

def runLive (url : String) : IO Unit := do
  let admin ← expect (← Conn.connectUrl url)
  let drop := do
    for schema in ["t281_app", "t281_benchmarks"] do
      expect (← admin.execUnit s!"DROP SCHEMA IF EXISTS {LeanDb.quoteIdent schema} CASCADE")
  try
    drop
    for schema in ["t281_benchmarks", "t281_app"] do
      expect (← admin.execUnit s!"CREATE SCHEMA {LeanDb.quoteIdent schema}")
    -- Each partition is verified in its own schema; the read-only one first.
    let bench ← expect (← Conn.connectUrl url)
    let app ← expect (← Conn.connectUrl url)
    try
      expect (← bench.execUnit "SET search_path TO \"t281_benchmarks\"")
      expect (← app.execUnit "SET search_path TO \"t281_app\", \"t281_benchmarks\"")
      let .error _ ← PgM.run app (verifyPartition specs partitions (some "t281_benchmarks"))
        | throw (IO.userError "a partition verified outside its schema")
      expect (← PgM.run bench (verifyPartition specs partitions (some "t281_benchmarks")))
      expect (← PgM.run app (verifyPartition specs partitions (some "t281_app")))
      -- Idempotent: the stamped fingerprints match.
      expect (← PgM.run bench (verifyPartition specs partitions (some "t281_benchmarks")))
      expect (← PgM.run app (verifyPartition specs partitions (some "t281_app")))
      check ((← placement admin "t281_benchmarks_kernel") == "t281_benchmarks") "kernel table placement"
      check ((← placement admin "t281_app_run") == "t281_app") "run table placement"
      check ((← placement admin "ix_t281_app_run_byNote") == "t281_app") "index placement"
      -- One session over both partitions runs the seeder and a joined view across them.
      let seeded ← expect (← PgM.run app (runCommand (s := PartitionSchema) (seed.withResources seed.Requirements.infer)))
      check (seeded.toOption == some 2) "seed across partitions"
      let page ← expect (← PgM.run app (runQuery (s := PartitionSchema)
        (RunCard.query.withResources RunCard.query.Requirements.infer {})))
      let .ok page := page | throw (IO.userError "joined view across partitions failed")
      check (page.rows.map (fun row => (row.note, row.title, row.slug)) ==
        #[("first", "Kernel A", "a"), ("second", "Kernel B", "b")] && page.totalCount == some 2)
        "joined view across partitions"
      -- The cross-partition foreign key is enforced (restrict) by PostgreSQL.
      let .error _ ← admin.execUnit "DELETE FROM \"t281_benchmarks\".\"t281_benchmarks_kernel\""
        | throw (IO.userError "cross-partition foreign key did not restrict the delete")
      IO.println "partition% on PostgreSQL: per-partition schemas, qualified FK, joined view PASS"
    finally
      bench.close
      app.close
  finally
    try drop finally admin.close

end TestsPostgres.Partitions
