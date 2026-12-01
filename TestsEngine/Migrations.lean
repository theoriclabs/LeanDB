import TestsEngine.EndToEnd

/-! Migrations: additive auto-apply, loud destruction, world rebuilds; missing
schema metadata (#133); PRAGMA restore on error paths (#71); the custom-step
transaction guard (#75). -/

open LeanDb

/-! ## Migrations (additive auto-apply, loud destruction, world rebuilds) -/

private def migDbPath : System.FilePath := ".lake" / "leandb_test_mig.sqlite"

def col (name : String) (ty : SqlType) (nullable : Bool := false)
    (enum : Option (Array String) := none) (dflt : Option Col := none) : ColumnSpec :=
  { name, sqlType := ty, nullable, fkTable := none, enum, dflt }

def testMigrations : IO Unit := do
  if ← migDbPath.pathExists then IO.FS.removeFile migDbPath
  let v1 : TableSpec := ⟨"author", #[col "name" .text], #[], none⟩
  let v2 : TableSpec := ⟨"author", #[col "name" .text, col "nick" .text (nullable := true)], #[], none⟩
  let vBad : TableSpec := ⟨"author", #[col "name" .text, col "age" .integer], #[], none⟩
  -- create at v1 and put a row in
  discard <| expectOk (← withDb migDbPath [v1] (pure ())) "create at v1"
  let db ← SQLite.open migDbPath
  db.exec "INSERT INTO author (name) VALUES ('Ada')"
  -- additive migration applies
  let r ← migrate migDbPath [v2] (apply := true)
  let (_, report?) ← expectOk r "additive migrate"
  check ((report?.map (·.applied)).getD [] == ["add column \"author\".\"nick\""])
    "add-column step applied"
  discard <| expectOk (← withDb migDbPath [v2] (pure ())) "open at v2 after migrate"
  -- NOT NULL addition is refused with guidance
  expectErr (← migrate migDbPath [vBad] (apply := true)) "migrate" "NOT NULL column refused"
  -- ...but a NOT NULL column WITH a default backfills existing rows
  let vDef : TableSpec := ⟨"author",
    #[col "name" .text, col "nick" .text (nullable := true),
      col "score" .integer (dflt := some (.int 7))], #[], none⟩
  discard <| expectOk (← migrate migDbPath [vDef] (apply := true)) "defaulted NOT NULL add"
  let dbv ← SQLite.open migDbPath
  let stv ← dbv.prepare "SELECT score FROM author WHERE name = 'Ada'"
  discard <| stv.step
  check ((← stv.columnInt64 0) == 7) "existing row took the declared default"
  -- destructive requires the flag
  expectErr (← migrate migDbPath [v1] (apply := true)) "migrate" "destructive needs flag"
  discard <| expectOk (← migrate migDbPath [v1] (apply := true) (allowDestructive := true))
    "destructive with flag"
  -- R3 idempotence: a migrate at the head is a typed no-op — the report
  -- says so, carries the code fingerprint, and the journal gains no row
  let journalRows : IO Nat := do
    let st ← (← SQLite.open migDbPath).prepare "SELECT COUNT(*) FROM _leandb_migrations"
    if ← st.step then return (← st.columnInt64 0).toNatClampNeg else return 0
  let journaled ← journalRows
  let (_, head?) ← expectOk (← migrate migDbPath [v1] (apply := true)) "migrate at the head"
  check (((head?.map (·.applied)).getD []).isEmpty) "no steps at the head"
  check (((head?.map (·.notes)).getD []) == ["schema already up to date"])
    "the head migrate reports the no-op"
  check (((head?.map (·.fingerprint)).getD "") == fingerprint [v1])
    "the head migrate reports the code fingerprint"
  check ((← journalRows) == journaled) "the head migrate leaves the journal alone"
  -- verify after migrate: the verdict is stable, and no journal row appears
  let vconn ← expectOk (← openDbRaw migDbPath) "reopen for verify"
  discard <| expectOk (← vconn.verify [v1]) "verify stays in sync after migrate"
  check ((← journalRows) == journaled) "verify writes no journal row"
  -- closed-world rebuild: grow, then a shrink that data refuses
  if ← migDbPath.pathExists then IO.FS.removeFile migDbPath
  let small := ⟨"todo", #[col "title" .text, col "status" .text (enum := some #["a", "b"])], #[], none⟩
  let grown : TableSpec :=
    ⟨"todo", #[col "title" .text, col "status" .text (enum := some #["a", "b", "c"])], #[], none⟩
  let shrunk : TableSpec := ⟨"todo", #[col "title" .text, col "status" .text (enum := some #["a"])], #[], none⟩
  discard <| expectOk (← withDb migDbPath [small] (pure ())) "create small world"
  let db2 ← SQLite.open migDbPath
  db2.exec "INSERT INTO todo (title, status) VALUES ('x', 'b')"
  let (_, rep) ← expectOk (← migrate migDbPath [grown] (apply := true)) "grow world"
  check (((rep.map (·.applied)).getD []).any (·.startsWith "rebuild")) "grow is a rebuild"
  let db3 ← SQLite.open migDbPath
  db3.exec "INSERT INTO todo (title, status) VALUES ('y', 'c')"   -- new CHECK admits 'c'
  -- shrink to just 'a': rows say 'b'/'c' → CHECK fails during copy → rolled back
  expectErr (← migrate migDbPath [shrunk] (apply := true)) "migrate"
    "world shrink refused by nonconforming data"
  let db4 ← SQLite.open migDbPath
  let stmt ← db4.prepare "SELECT count(*) FROM todo"
  discard <| stmt.step
  check ((← stmt.columnInt64 0) == 2) "rollback kept the data"
  -- Corrupt metadata is not an empty schema: migration must stop instead
  -- of blessing the live database with a new fingerprint.
  db4.exec "UPDATE _leandb_meta SET value = 'not-json' WHERE key = 'schema_json'"
  expectErr (← migrate migDbPath [grown] (apply := false)) "migrate"
    "invalid stored schema metadata must be reported"


/-! ## Missing schema metadata is not a fresh instance (#133) -/

def testMissingMigrationSchema : IO Unit := do
  let path : System.FilePath := ".lake" / "leandb_test_missing_schema.sqlite"
  -- Both a foreign file and an engine instance with lost metadata must
  -- refuse preview and apply, even when the requested schema is empty.
  for stamped in [false, true] do
    if ← path.pathExists then IO.FS.removeFile path
    let conn ← expectOk (← openDbRaw path) "open missing-schema fixture"
    conn.raw.exec "CREATE TABLE author (id INTEGER PRIMARY KEY, incompatible TEXT)"
    conn.raw.exec "INSERT INTO author VALUES (1, 'preserve me')"
    if stamped then
      writeMeta conn.raw "schema_fingerprint" "old-fingerprint"
      writeMeta conn.raw "schema_version" "7"
    for specs in [[Entity.spec Author], []] do
      for apply in [false, true] do
        match ← migrateOn conn specs { apply } with
        | .ok _ => throw <| IO.userError "FAIL: missing schema metadata must refuse migration"
        | .error e =>
            check (e.code == "migrate" && (e.message.splitOn "schema_json").length > 1 &&
              (e.message.splitOn "author").length > 1)
              s!"missing schema refusal names metadata and existing table: {e}"
        check ((← readStoredSchemaChecked conn).toOption == some none)
          "refusal does not stamp schema_json"
        check ((← readMeta conn.raw "schema_fingerprint") ==
          if stamped then some "old-fingerprint" else none)
          "refusal preserves fingerprint"
        check ((← readMeta conn.raw "schema_version") == if stamped then some "7" else none)
          "refusal preserves version"
        let rows ← conn.raw.prepare "SELECT incompatible FROM author WHERE id = 1"
        check (← rows.step) "refusal preserves the row"
        check ((← rows.columnText 0) == "preserve me") "refusal preserves stored values"
        let journal ← conn.raw.prepare "SELECT COUNT(*) FROM _leandb_migrations"
        discard <| journal.step
        check ((← journal.columnInt64 0) == 0) "refusal is not journaled"
  -- Internal bookkeeping tables do not prevent a genuinely fresh migration.
  if ← path.pathExists then IO.FS.removeFile path
  let fresh ← expectOk (← openDbRaw path) "open fresh migration fixture"
  discard <| expectOk (← migrateOn fresh [Entity.spec Author] {}) "preview fresh migration"
  check ((← readStoredSchemaChecked fresh).toOption == some none) "preview does not stamp"
  discard <| expectOk (← migrateOn fresh [Entity.spec Author] { apply := true }) "apply fresh migration"
  discard <| expectOk (← fresh.verify [Entity.spec Author]) "fresh migration verifies"

/-! ## Migration error paths restore the session PRAGMAs (#71)

A failed migration must leave the session connection as it found it. The
live #71 scenario: a custom step commits the transaction away, so the
migration's own COMMIT fails ("no transaction is active") and the catch's
ROLLBACK fails the same way — the failure used to escape with
`foreign_keys=OFF` and `legacy_alter_table=ON` still in force. -/

private def migLeakDbPath : System.FilePath := ".lake" / "leandb_test_mig_leak.sqlite"

def testMigrationErrorPragmas : IO Unit := do
  if ← migLeakDbPath.pathExists then IO.FS.removeFile migLeakDbPath
  let v1 : TableSpec := ⟨"author", #[col "name" .text], #[], none⟩
  let v2 : TableSpec := ⟨"author", #[col "name" .text, col "nick" .text (nullable := true)], #[], none⟩
  discard <| expectOk (← withDb migLeakDbPath [v1] (pure ())) "create v1"
  let conn ← expectOk (← openDbRaw migLeakDbPath) "reopen v1"
  let m : Migration :=
    { fromFingerprint := fingerprint [v1]
      toFingerprint := fingerprint [v2]
      snapshot := [v2]
      steps := [.custom "commit early" (fun c => c.raw.exec "COMMIT")] }
  expectErr (← m.applyOn conn [v1] (toVersion := 1) (allowDestructive := false) (backup := none))
    "migrate" "a commit-early custom step must fail the migration"
  let fk ← conn.raw.prepare "PRAGMA foreign_keys"
  discard <| fk.step
  check ((← fk.columnInt64 0) == 1)
    s!"foreign_keys restored after a failed migration (got {← fk.columnInt64 0})"
  let lat ← conn.raw.prepare "PRAGMA legacy_alter_table"
  discard <| lat.step
  check ((← lat.columnInt64 0) == 0) "legacy_alter_table restored after a failed migration"
  -- the rogue COMMIT dissolved the transaction, so the catch skipped both
  -- the ROLLBACK and the poison (#72/#75): the connection sits in a
  -- well-defined autocommit state and later verbs run normally
  check ((← conn.poisoned.get).isNone) "connection not poisoned"
  let alive ← conn.raw.prepare "SELECT COUNT(*) FROM author"
  discard <| alive.step
  check ((← alive.columnInt64 0) == 0) "a later verb works on the clean connection"

/-! ## A custom step may not end the engine's migration transaction (#75) -/

private def rogueDbPath : System.FilePath := ".lake" / "leandb_test_rogue.sqlite"

def testCustomStepTxGuard : IO Unit := do
  -- a migration whose steps are all custom: the snapshot is unchanged, so
  -- the mechanical plan is empty and the steps run raw inside the engine's
  -- BEGIN..COMMIT span
  let v0 : List TableSpec := [Entity.spec Author]
  let mig (steps : List Step) : Migration :=
    { fromFingerprint := fingerprint v0, toFingerprint := fingerprint v0,
      snapshot := v0, steps := steps }
  -- a step that COMMITs out from under the engine: the guard fires naming
  -- the step, the migration is a typed migrate error (not the confusing
  -- cannot-rollback sqlite failure), and the data written before the rogue
  -- COMMIT is — as the message warns — already committed
  if ← rogueDbPath.pathExists then IO.FS.removeFile rogueDbPath
  discard <| expectOk (← withDb rogueDbPath v0 do
    discard <| insert Author ⟨"Ada", 36⟩) "seed rogue instance"
  let conn ← expectOk (← openDbRaw rogueDbPath) "open rogue raw"
  let before ← instanceInfoOn conn
  let rogue : Migration := mig [
    .custom "add a row" fun conn =>
      conn.raw.exec "INSERT INTO author (name, age) VALUES ('Pre', 1)",
    .custom "commit out from under the engine" fun conn => conn.raw.exec "COMMIT"]
  match ← rogue.applyOn conn v0 1 false none with
  | .ok _ => throw <| IO.userError "FAIL: a rogue COMMIT must abort the migration"
  | .error e =>
      check (e.code == "migrate") s!"typed migrate error, got [{e.code}] {e.message}"
      check ((e.message.splitOn "step 2 (\"commit out from under the engine\")").length == 2)
        s!"names the step: {e.message}"
      check ((e.message.splitOn "may have been committed; inspect the journal").length == 2)
        s!"warns about the partial commit: {e.message}"
      check ((e.message.splitOn "cannot rollback").length == 1)
        s!"not the confusing rollback failure: {e.message}"
  -- the version metadata was not advanced and nothing was journaled, but
  -- the pre-rogue write is committed (exactly what the message warns of)
  check ((← instanceInfoOn conn) == before) "instance version untouched"
  let j ← conn.raw.prepare "SELECT COUNT(*) FROM _leandb_migrations"
  discard <| j.step
  check ((← j.columnInt64 0) == 0) "no journal entry for the failed migration"
  check ((← rogueCount) == 2) "data before the rogue COMMIT is committed"
  -- the aftermath is a clean refusal, not a poisoned connection: the
  -- engine never attempted the doomed ROLLBACK, and the connection sits
  -- in a well-defined autocommit state
  check ((← conn.poisoned.get).isNone) "connection not poisoned"
  -- the same guard catches a rogue ROLLBACK
  if ← rogueDbPath.pathExists then IO.FS.removeFile rogueDbPath
  discard <| expectOk (← withDb rogueDbPath v0 (pure ())) "recreate rogue instance"
  let conn ← expectOk (← openDbRaw rogueDbPath) "reopen rogue raw"
  let rollback : Migration := mig
    [.custom "rollback out from under the engine" fun conn => conn.raw.exec "ROLLBACK"]
  match ← rollback.applyOn conn v0 1 false none with
  | .ok _ => throw <| IO.userError "FAIL: a rogue ROLLBACK must abort the migration"
  | .error e =>
      check (e.code == "migrate" && (e.message.splitOn "step 1 (\"rollback out from under the engine\")").length == 2)
        s!"rogue ROLLBACK named: [{e.code}] {e.message}"
  -- a savepoint-safe nested transaction in a custom step still applies
  let safe : Migration := mig [
    .custom "savepoint-safe write" fun conn => do
      conn.raw.exec "SAVEPOINT step_sp"
      conn.raw.exec "INSERT INTO author (name, age) VALUES ('Safe', 40)"
      conn.raw.exec "RELEASE SAVEPOINT step_sp"]
  let r ← expectOk (← safe.applyOn conn v0 1 false none) "savepoint-safe step applies"
  check (r.applied == ["savepoint-safe write"]) s!"step journaled: {r.applied}"
  check ((← rogueCount) == 1) "the savepoint-safe write survived"
where
  rogueCount : IO Nat := do
    let st ← (← SQLite.open rogueDbPath).prepare "SELECT COUNT(*) FROM author"
    if ← st.step then return (← st.columnInt64 0).toNatClampNeg else return 0
