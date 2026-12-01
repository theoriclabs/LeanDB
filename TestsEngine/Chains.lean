import TestsEngine.Restore

/-! Chains: typed transforms; the restore writer guard (#76); the rebuild warning
(#85); strict schema JSON; foreign files and affinity adoption. -/

open LeanDb

/-! ## Chains: a typed transform carries rows the mechanical diff refuses -/

/-- `author` as stored at V0 (what `migrate freeze` would generate). -/
structure V0Author where
  name : String
  age : Int64
  deriving Repr, LeanDb.Entity


/-- #76: `restore` refuses with a typed `busy` error while another
    process holds the instance's write transaction, and the refusal
    destroys nothing; once the writer is gone the same restore succeeds. -/
def testRestoreWriterGuard : IO Unit := do
  if ← restoreDbPath.pathExists then IO.FS.removeFile restoreDbPath
  discard <| expectOk (← withDb restoreDbPath [Entity.spec Probe] (pure ()))
    "create the guard probe"
  let b : Base := { name := "r", tables := [CliTable.of Probe] }
  let inst := Instance.ofPath restoreDbPath
  let sess ← expectOk (← Cli.Session.open b inst) "open the guard probe"
  discard <| b.handle inst sess ["insert", "probe", "{\"label\":\"keep\"}"]
  -- a valid source, so the refusal can only come from the writer guard
  let bk ← b.handle inst sess ["backup"]
  let bkPath := (bk.getObjValAs? String "backup").toOption.getD ""
  -- a second connection takes the write transaction and holds it
  let other ← SQLite.open restoreDbPath
  other.exec "BEGIN IMMEDIATE"
  other.exec "INSERT INTO probe (label) VALUES ('writer')"
  let refused ← b.handle inst sess ["restore", bkPath]
  check ((refused.getObjValAs? Bool "ok").toOption == some false)
    s!"restore refused under a foreign writer: {refused}"
  check ((refused.getObjValAs? String "code").toOption == some "busy")
    s!"the refusal is a typed busy error: {refused}"
  let msg := (refused.getObjValAs? String "message").toOption.getD ""
  check ((msg.splitOn "writer").length > 1) s!"the refusal names the writer: {refused}"
  -- the refused swap destroyed nothing: the writer's transaction is
  -- still intact and commits, and the session then serves its row
  other.exec "COMMIT"
  let rows ← b.handle inst sess ["rows", "probe"]
  check ((rows.getObjValAs? Nat "count").toOption == some 2)
    s!"the foreign writer's row survived the refused swap: {rows}"
  -- and once no writer is active, the same restore succeeds
  let rs ← b.handle inst sess ["restore", bkPath]
  check ((rs.getObjValAs? Bool "ok").toOption == some true)
    s!"restore succeeds once the writer is gone: {rs}"
  let restored ← b.handle inst sess ["rows", "probe"]
  check ((restored.getObjValAs? Nat "count").toOption == some 1)
    s!"the restored instance holds the backup's rows: {restored}"

/-- V1: `age` becomes a closed `Cohort`, NOT NULL without a default — the
    diff refuses it; the transform decides. -/
inductive Cohort where
  | young | senior
  deriving Repr, DecidableEq, Ord, LeanDb.ClosedEnum

structure AuthorV1 where
  name : String
  cohort : Cohort
  deriving Repr, LeanDb.Entity

private def chainDbPath : System.FilePath := ".lake" / "leandb_test_chain.sqlite"

def testChain : IO Unit := do
  if ← chainDbPath.pathExists then IO.FS.removeFile chainDbPath
  let v0 : List TableSpec := [Entity.spec Author]
  -- the V1 snapshot keeps the table name `author` with the new columns
  let v1 : List TableSpec := [{ Entity.spec AuthorV1 with name := "author" }]
  let toV1 : V0Author → Except String AuthorV1 := fun old =>
    if old.age < 0 then .error s!"negative age {old.age}"
    else .ok { name := old.name, cohort := if old.age ≥ 50 then .senior else .young }
  let migration : Migration := {
    fromFingerprint := fingerprint v0
    toFingerprint := fingerprint v1
    snapshot := v1
    steps := [Step.transformT V0Author AuthorV1 toV1 (table := "author")] }
  let chain : Chain := { origin := v0, migrations := [migration] }
  -- the chain checks against the head schema, and refuses a stale one
  if let .error m := chain.check v1 then throw <| IO.userError s!"FAIL: chain head is v1: {m}"
  match chain.check v0 with
  | .ok () => throw <| IO.userError "FAIL: chain.check must refuse a stale head"
  | .error m => check (m.startsWith "the code's schema") s!"stale head named: {m}"
  -- refusals name the table; covering it lets the plan through
  check ((Freeze.refusals v0 v1).map (·.1) == ["author"]) "refusal names author"
  check ((planMigration v0 v1).toOption.isNone) "uncovered plan refuses"
  check ((planMigration v0 v1 ["author"]).toOption.isSome) "covered plan rebuilds"
  -- an instance at V0 with rows
  discard <| expectOk (← withDb chainDbPath v0 do
    discard <| insert Author ⟨"Ada", 36⟩
    discard <| insert Author ⟨"Grace", 85⟩) "seed at v0"
  let conn ← expectOk (← openDbRaw chainDbPath) "open raw"
  check ((chain.versionOf? (fingerprint v0)) == some 0) "instance fingerprint is V0"
  -- apply: the transform rewrites both rows, keeping ids
  let r ← expectOk (← migration.applyOn conn v0 1 (allowDestructive := true) none) "apply V0→V1"
  check (r.applied.any (·.startsWith "transform rows of \"author\"") && r.applied.any (fun a => (a.splitOn ": 2 rows").length == 2))
    s!"transform applied to 2 rows: {r.applied}"
  check (r.fromVersion == some 0 && r.toVersion == some 1) "versions journaled"
  let (fp, ver) ← instanceInfoOn conn
  check (fp == some (fingerprint v1) && ver == some 1) "instance now at V1"
  let db ← SQLite.open chainDbPath
  let st ← db.prepare "SELECT id, name, cohort FROM author ORDER BY id"
  let mut rows : Array (Int64 × String × String) := #[]
  repeat
    if ← st.step then rows := rows.push (← st.columnInt64 0, ← st.columnText 1, ← st.columnText 2)
    else break
  check (rows == #[(1, "Ada", "young"), (2, "Grace", "senior")]) s!"rows transformed with ids kept: {rows}"
  -- R3 idempotence: reopening the migrated instance adopts nothing — the
  -- fingerprint is already stamped, so adopt is none, the version stays
  -- V1, and verify holds its verdict without a new journal row
  let reopened ← expectOk (← openDbRaw chainDbPath) "reopen the migrated instance"
  check ((← chain.adopt reopened).isNone) "a stamped instance adopts nothing"
  let (fp2, ver2) ← instanceInfoOn reopened
  check (fp2 == some (fingerprint v1) && ver2 == some 1) "same version, no re-stamp"
  discard <| expectOk (← reopened.verify v1) "verify holds the verdict after adopt"
  let jst ← (← SQLite.open chainDbPath).prepare "SELECT COUNT(*) FROM _leandb_migrations"
  discard <| jst.step
  check ((← jst.columnInt64 0) == 1) "the journal still names only the applied migration"
  -- a rejecting transform aborts the whole migration: nothing changes
  if ← chainDbPath.pathExists then IO.FS.removeFile chainDbPath
  discard <| expectOk (← withDb chainDbPath v0 do
    discard <| insert Author ⟨"Ada", 36⟩
    discard <| insert Author ⟨"Bad", 0⟩) "seed again"
  (← SQLite.open chainDbPath).exec "UPDATE author SET age = -1 WHERE name = 'Bad'"
  let conn ← expectOk (← openDbRaw chainDbPath) "open raw again"
  match ← migration.applyOn conn v0 1 (allowDestructive := true) none with
  | .ok _ => throw <| IO.userError "FAIL: a rejecting transform must abort"
  | .error e =>
      check ((e.message.splitOn "row 2 of \"author\": negative age -1").length == 2) s!"names the row: {e.message}"
  let (fp, _) ← instanceInfoOn conn
  check (fp == some (fingerprint v0)) "still at V0 after the abort"
  check ((← rowCountOf chainDbPath) == 2) "rows untouched after the abort"
where
  rowCountOf (p : System.FilePath) : IO Nat := do
    let st ← (← SQLite.open p).prepare "SELECT COUNT(*) FROM author"
    if ← st.step then return (← st.columnInt64 0).toNatClampNeg else return 0

/-- Issue 85: `migrate status` must warn by name that a pending rebuild
    drops the table's uncarried indexes and invalidates its views — when
    the import report sits next to the instance — and stay silent without
    a destructive step or without the report. -/
def testStatusRebuildWarning : IO Unit := do
  -- shaped like the legacy example's report: kind/name/tables per entry
  let report := Lean.Json.mkObj [
    ("notCarried", Lean.Json.arr #[
      Lean.Json.mkObj [("kind", Lean.Json.str "view"), ("name", Lean.Json.str "big_orders"),
        ("reason", Lean.Json.str "…"), ("tables", Lean.Json.arr #[Lean.Json.str "orders"])],
      Lean.Json.mkObj [("kind", Lean.Json.str "index"), ("name", Lean.Json.str "idx_orders_customer"),
        ("reason", Lean.Json.str "…"), ("tables", Lean.Json.arr #[Lean.Json.str "orders"])]])]
  -- the legacy scenario: pending V1 rebuilds `orders`, report present
  let notes := Cli.rebuildReportNotes report #[(1, "orders", "rebuilds")]
  check (notes.size == 1 && notes[0]!.contains "V1" &&
      notes[0]!.contains "idx_orders_customer" && notes[0]!.contains "big_orders")
    s!"the warning names the casualties: {notes}"
  -- nothing destructive pending → no warning
  check ((Cli.rebuildReportNotes report #[]).isEmpty) "no pending rebuild, no warning"
  -- a rebuild of a table the report says owns nothing → no warning
  check ((Cli.rebuildReportNotes report #[(1, "customers", "rebuilds")]).isEmpty)
    "a table without uncarried features stays quiet"
  -- a drop is worded as a drop
  check ((Cli.rebuildReportNotes report #[(2, "orders", "drops")]).any fun n =>
      n.contains "V2 drops \"orders\"" && n.contains "idx_orders_customer")
    s!"drop wording: {Cli.rebuildReportNotes report #[(2, "orders", "drops")]}"
  -- file lookup: the report next to the instance (its directory), and at
  -- the package root above it — the generated layout
  let dir : System.FilePath := ".lake" / "leandb_test_import_report"
  unless ← dir.pathExists do IO.FS.createDir dir
  IO.FS.writeFile (dir / "import-report.json") report.pretty
  let warned ← Cli.importReportNotes (Instance.ofPath (dir / "legacy.sqlite")) #[(1, "orders", "rebuilds")]
  check (warned.any (·.contains "big_orders")) "the report next to the instance drives the warning"
  unless ← (dir / "data").pathExists do IO.FS.createDir (dir / "data")
  let warnedRoot ← Cli.importReportNotes (Instance.ofPath (dir / "data" / "legacy.sqlite")) #[(1, "orders", "rebuilds")]
  check (warnedRoot.any (·.contains "idx_orders_customer")) "the report at the package root is found"
  -- no report anywhere next to the instance → silent
  let quietDir : System.FilePath := ".lake" / "leandb_test_no_report"
  let quiet ← Cli.importReportNotes (Instance.ofPath (quietDir / "legacy.sqlite")) #[(1, "orders", "rebuilds")]
  check (quiet.isEmpty) "no report, no warning"
  -- end to end through a chained base's `migrate status`: a pending drop
  -- of a table the report names → the warning; a pending create-only
  -- migration with the same report → silent
  let dir : System.FilePath := ".lake" / "leandb_test_rebuild_status"
  unless ← dir.pathExists do IO.FS.createDir dir
  let bookReport := Lean.Json.mkObj [("notCarried", Lean.Json.arr #[
    Lean.Json.mkObj [("kind", Lean.Json.str "index"), ("name", Lean.Json.str "ix_book"),
      ("reason", Lean.Json.str "…"), ("tables", Lean.Json.arr #[Lean.Json.str "book"])],
    Lean.Json.mkObj [("kind", Lean.Json.str "view"), ("name", Lean.Json.str "cheap_books"),
      ("reason", Lean.Json.str "…"), ("tables", Lean.Json.arr #[Lean.Json.str "book"])]])]
  IO.FS.writeFile (dir / "import-report.json") bookReport.pretty
  let b0 : Base := { name := "rb", tables := [CliTable.of Author, CliTable.of Book] }
  let bDrop : Base := { name := "rb", tables := [CliTable.of Author] }
  let bAdd : Base := { name := "rb", tables := [CliTable.of Author, CliTable.of Book, CliTable.of Marker] }
  let migDrop : Migration :=
    { fromFingerprint := fingerprint b0.specs
      toFingerprint := fingerprint bDrop.specs
      snapshot := bDrop.specs }
  let migAdd : Migration :=
    { fromFingerprint := fingerprint b0.specs
      toFingerprint := fingerprint bAdd.specs
      snapshot := bAdd.specs }
  let dropChain : Base := { bDrop with chain := some { origin := b0.specs, migrations := [migDrop] } }
  let addChain : Base := { bAdd with chain := some { origin := b0.specs, migrations := [migAdd] } }
  let instDrop := Instance.ofPath (dir / "drop.sqlite")
  discard <| expectOk (← Cli.Session.open b0 instDrop) "seed the drop instance at V0"
  let dropSess ← expectOk (← Cli.Session.open dropChain instDrop) "open the drop chain"
  let dropStatus ← dropChain.handle instDrop dropSess ["migrate", "status"]
  let dropNotes := (dropStatus.getObjValAs? (Array String) "notes").toOption.getD #[]
  check (dropNotes.any (·.contains "ix_book") && dropNotes.any (·.contains "cheap_books"))
    s!"status warns by name for the pending drop: {dropStatus}"
  let instAdd := Instance.ofPath (dir / "add.sqlite")
  discard <| expectOk (← Cli.Session.open b0 instAdd) "seed the add instance at V0"
  let addSess ← expectOk (← Cli.Session.open addChain instAdd) "open the add chain"
  let addStatus ← addChain.handle instAdd addSess ["migrate", "status"]
  let addNotes := (addStatus.getObjValAs? (Array String) "notes").toOption.getD #[]
  check (addNotes.all fun n => !n.contains "ix_book" &&
      !(toString addStatus).contains "import-report.json")
    s!"a non-destructive pending migration stays silent: {addNotes}"

private def adoptDbPath : System.FilePath := ".lake" / "leandb_test_adopt.sqlite"


private def colRating : ColumnSpec := (Entity.spec Book).columns.getD 2 default

def testStrictSchemaJson : IO Unit := do
  -- a valid spec still round-trips byte for byte
  let c := Entity.spec Book
  for col in c.columns do
    check ((ColumnSpec.fromJson? col.toJson).toOption == some col) s!"ColumnSpec round trip: {col.name}"
  -- a present-but-malformed optional is an ERROR, not an absence: the
  -- lossy decode would make migrate diff a schema that was never stored
  let bad : List (String × Lean.Json) := [
    ("references", Lean.Json.num 3),
    ("enum", Lean.Json.arr #[Lean.Json.str "a", Lean.Json.num 1]),
    ("enumSet", Lean.Json.arr #[Lean.Json.bool true]),
    ("default", Lean.Json.str "junk"),
    ("shape", Lean.Json.num 7),
    ("group", Lean.Json.arr #[]),
    ("cascade", Lean.Json.str "yes")]
  for (key, v) in bad do
    let j := (colRating.toJson).mergeObj (Lean.Json.mkObj [(key, v)])
    check ((ColumnSpec.fromJson? j).isOk == false) s!"malformed \"{key}\" is refused, not dropped"
  -- an ABSENT optional is still fine, and the untouched spec round-trips
  check ((ColumnSpec.fromJson? colRating.toJson).toOption == some colRating)
    "the untouched spec decodes"

/-- An adopted file keeps whatever declared types it was created with:
    BIGINT, VARCHAR — affinity synonyms of INTEGER and TEXT. The snapshot
    records the canonical spelling, so `matchesSnapshot` must normalize by
    SQLite's affinity rules; a raw string comparison matches no version,
    the file is stamped at the head, and the migrations in between
    silently never run. -/
private def foreignDbPath : System.FilePath := ".lake" / "leandb_test_foreign.sqlite"

/-- A file no LeanDB engine ever created — user tables, no schema meta —
    must be refused at open, not silently stamped as this base's
    instance: the stamped metadata would lie, later verbs would fail with
    raw SQL errors instead of a typed mismatch, and `migrate` would plan
    from a phantom baseline. -/
def testForeignFileRefused : IO Unit := do
  if ← foreignDbPath.pathExists then IO.FS.removeFile foreignDbPath
  let db ← SQLite.open foreignDbPath
  db.exec "CREATE TABLE user (weird_col BLOB NOT NULL)"
  db.exec "INSERT INTO user VALUES (x'00')"
  let r ← openDb foreignDbPath schema
  expectErr r "migrate" "a foreign file with tables is refused, not adopted silently"
  match r with
  | .error e =>
      check ((e.message.splitOn "import-sqlite").length > 1) s!"the refusal points at import-sqlite, got {e.message}"
  | .ok _ => pure ()
  let stamped ← (← SQLite.open foreignDbPath).prepare "SELECT COUNT(*) FROM _leandb_meta"
  discard <| stamped.step
  check ((← stamped.columnInt64 0) == 0) "no meta was stamped onto the foreign file"
  -- a fresh file still opens and stamps normally
  if ← foreignDbPath.pathExists then IO.FS.removeFile foreignDbPath
  discard <| expectOk (← withDb foreignDbPath schema do discard <| insert Author ⟨"Ada", 36⟩)
    "a fresh file opens and stamps"

def testAdoptAffinity : IO Unit := do
  if ← adoptDbPath.pathExists then IO.FS.removeFile adoptDbPath
  let colX : ColumnSpec := { name := "x", sqlType := .integer, nullable := false, fkTable := none }
  let colT : ColumnSpec := { name := "t", sqlType := .text, nullable := false, fkTable := none }
  let v0 : List TableSpec := [⟨"t", #[colX, colT], #[], none⟩]
  -- V1: one more column, nullable — a mechanical, non-destructive step
  let colZ : ColumnSpec := { name := "z", sqlType := .text, nullable := true, fkTable := none }
  let v1 : List TableSpec := [⟨"t", #[colX, colT, colZ], #[], none⟩]
  let mig : Migration :=
    { fromFingerprint := (fingerprint v0), toFingerprint := (fingerprint v1), snapshot := v1 }
  let chain : Chain := { origin := v0, migrations := [mig] }
  -- the imported file, with affinity-synonym declared types
  let db ← SQLite.open adoptDbPath
  db.exec "CREATE TABLE t (id INTEGER PRIMARY KEY AUTOINCREMENT, x BIGINT NOT NULL, t VARCHAR(20) NOT NULL)"
  db.exec "INSERT INTO t (x, t) VALUES (1, 'a')"
  let conn ← expectOk (← openDbRaw adoptDbPath) "open the adopted file raw"
  let adopted ← chain.adopt conn
  check (adopted == some 0) s!"the BIGINT/VARCHAR file is adopted at V0, got {repr adopted}"
  -- the pending V0→V1 step is now visible and applies mechanically
  let r ← expectOk (← migrateOn conn v1 { apply := true }) "apply the pending step"
  check (r.2.map (·.fingerprint) == some (fingerprint v1)) "instance moved to V1"
  let st ← (← SQLite.open adoptDbPath).prepare "SELECT z FROM t WHERE id = 1"
  discard <| st.step
  check ((← st.columnType 0) == .null) "the added column is NULL for the old row"
