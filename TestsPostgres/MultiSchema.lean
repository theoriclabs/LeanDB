import LeanDb.Postgres.Listener
import LeanDb.Postgres.Migrate

/-! # THE-283 live tests: schema-bound pools, eviction, rollback, scoped NOTIFY

Only run when `LEANDB_PG_URL` is set. Uses schemas `leandb_t283_bench` and
`leandb_t283_app`, dropped at the start of each run. -/

namespace TestsPostgres.MultiSchema

open LeanDb.Postgres
open LeanDb (TableSpec)

private def check (pass : Bool) (message : String) : IO Unit :=
  unless pass do throw (IO.userError message)

private def expect [ToString ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error err => throw (IO.userError (toString err))

private def benchSchema := "leandb_t283_bench"
private def appSchema := "leandb_t283_app"

private def specs : List TableSpec :=
  [{ name := "items", columns := #[{ name := "label", sqlType := .text, nullable := false, fkTable := none }] }]

private def scalar (pool : Pool) (sql : String) : IO Int64 := do
  let some row ← expect (← pool.withConn (queryOne? sql)) | throw (IO.userError s!"no row: {sql}")
  expect (row.getAs (α := Int64) 0)

private def mkPool (base : ConnConfig) (schema : String) (readOnly : Bool)
    (tweak : PoolConfig → PoolConfig := id) : IO Pool := do
  expect (← Pool.new (tweak { conn := { base with schema := some schema, readOnly }, maxConnections := 2 }))

def runLive (url : String) : IO Unit := do
  let base ← expect (ConnConfig.parseUrl url)
  let admin ← expect (← Pool.new { conn := base, maxConnections := 2 })
  for s in [benchSchema, appSchema] do
    discard <| expect (← admin.withConn (execSimple s!"DROP SCHEMA IF EXISTS \"{s}\" CASCADE"))
  -- A read-only pool never creates its schema: it fails closed instead of
  -- silently falling back to `public`.
  match ← Pool.new { conn := { base with schema := some benchSchema, readOnly := true }, minIdle := 1 } with
  | .ok p => p.close; throw (IO.userError "read-only pool bound to a missing schema")
  | .error _ => pure ()
  -- Seed the benchmarks schema read-write, then reopen it read-only.
  let benchRw ← mkPool base benchSchema false
  discard <| expect (← benchRw.withConn (verify specs))
  discard <| expect (← benchRw.withConn (execUnit "INSERT INTO items (label) VALUES ('bench')"))
  let bench ← mkPool base benchSchema true
  let app ← mkPool base appSchema false (fun c => { c with idleProbeAfterMs := 0, maxConnections := 1 })
  -- Independent migrations: each schema owns its metadata and `items`.
  discard <| expect (← app.withConn (verify specs))
  for s in [benchSchema, appSchema] do
    let n ← scalar admin s!"SELECT count(*) FROM pg_catalog.pg_class c JOIN pg_catalog.pg_namespace n \
      ON n.oid = c.relnamespace WHERE n.nspname = '{s}' AND c.relname IN ('_leandb_meta', '_leandb_entity_revisions', 'items')"
    check (n == 3) s!"schema {s} should hold its own metadata and items ({n})"
  check ((← scalar admin "SELECT count(*) FROM pg_catalog.pg_class c JOIN pg_catalog.pg_namespace n \
      ON n.oid = c.relnamespace WHERE n.nspname = 'public' AND c.relname = '_leandb_meta'") == 0)
    "schema-bound migration leaked metadata into public"
  -- Isolation + read-only enforcement.
  discard <| expect (← app.withConn (execUnit "INSERT INTO items (label) VALUES ('app1')"))
  check ((← scalar bench "SELECT count(*) FROM items") == 1) "bench sees only its own rows"
  check ((← scalar app "SELECT count(*) FROM items") == 1) "app sees only its own rows"
  match ← bench.withConn (execUnit "INSERT INTO items (label) VALUES ('nope')") with
  | .error (.server f) => check (f.code == "25006") s!"expected read_only_sql_transaction, got {f.code}"
  | other => throw (IO.userError s!"read-only pool accepted a write: {other.isOk}")
  match ← bench.withConn (execUnit "CREATE TABLE sneaky (id int)") with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError "read-only pool accepted DDL")
  -- Dirty release: an open transaction is rolled back, not committed or leaked.
  let pid1 ← scalar app "SELECT pg_backend_pid()::bigint"
  discard <| expect (← app.withConn (do
    execUnit "BEGIN"
    execUnit "INSERT INTO items (label) VALUES ('uncommitted')"))
  check ((← scalar app "SELECT count(*) FROM items") == 1) "dirty transaction leaked into the next borrower"
  check ((← scalar app "SELECT pg_backend_pid()::bigint") == pid1) "rolled-back connection should be reused"
  -- Severed backend: the idle connection is evicted and replaced transparently.
  discard <| expect (← admin.withConn (execSimple s!"SELECT pg_terminate_backend({pid1})"))
  IO.sleep 200
  let pid2 ← scalar app "SELECT pg_backend_pid()::bigint"
  check (pid2 != pid1) "terminated backend should have been replaced"
  check ((← app.stats) == (1, 0)) "pool accounting after eviction"
  -- Schema-scoped LISTEN/NOTIFY: same logical channel, no cross-delivery.
  let sub ← expect (← app.listen "events")
  try
    discard <| expect (← benchRw.publish "events" "from-bench")
    discard <| expect (← app.publish "events" "from-app")
    let some n ← sub.recvTimeout 3000 | throw (IO.userError "app did not receive its notification")
    check (n.channel == "events" && n.payload == "from-app") s!"unexpected notification {n.channel}/{n.payload}"
    check ((← sub.recvTimeout 300).isNone) "bench notification crossed into app"
    -- Listener reconnect: kill the dedicated LISTEN backend; delivery resumes.
    discard <| expect (← admin.withConn (execSimple s!"SELECT pg_terminate_backend(pid) FROM pg_stat_activity \
      WHERE query = 'LISTEN \"{appSchema}.events\"' AND pid <> pg_backend_pid()"))
    let mut got := false
    for i in [:40] do
      discard <| expect (← app.publish "events" s!"after-{i}")
      if let some n ← sub.recvTimeout 250 then
        if n.payload.startsWith "after-" then
          got := true
          break
    check got "listener did not reconnect after its backend was terminated"
  finally
    sub.close
  for p in [bench, benchRw, app, admin] do p.close
  let cleanup ← expect (← Pool.new { conn := base })
  for s in [benchSchema, appSchema] do
    discard <| expect (← cleanup.withConn (execSimple s!"DROP SCHEMA IF EXISTS \"{s}\" CASCADE"))
  cleanup.close
  IO.println "LeanDb.Postgres multi-schema/pool-eviction/rollback/scoped-NOTIFY live tests PASS"

end TestsPostgres.MultiSchema
