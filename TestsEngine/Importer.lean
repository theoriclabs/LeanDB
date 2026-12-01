import TestsEngine.Storage

/-! Importer: what it reports as not carried (§5.3). -/

open LeanDb

/-! ## Importer: what it reports as not carried (§5.3 — partial support is
fine, *silent* partiality is not). `planOf` is pure, so this drives it
over a hand-built schema rather than a database file. -/

section Importer
open LeanDb.Import

/-- A table whose DDL *looks* like it has UNIQUE and CHECK but does not, and
    which `PRAGMA index_list` correctly reports as index-free. -/
private def phantomTable : RawTable :=
  { name := "phantom"
    createSql :=
      "CREATE TABLE phantom (\n" ++
      "  id INTEGER PRIMARY KEY,\n" ++
      "  check_digit TEXT NOT NULL,          -- looks like CHECK but is not\n" ++
      "  unique_ref TEXT,                    -- looks like UNIQUE but is not\n" ++
      "  label TEXT NOT NULL DEFAULT 'UNIQUE and CHECK live here',\n" ++
      "  \"CHECK\" TEXT,\n" ++
      "  [unique] TEXT\n" ++
      "  /* a comment that says UNIQUE and CHECK */\n" ++
      ")"
    columns := #[
      { name := "id", declType := "INTEGER", notnull := true, pkIndex := 1,
        defaultSql := none },
      { name := "check_digit", declType := "TEXT", notnull := true,
        pkIndex := 0, defaultSql := none },
      { name := "unique_ref", declType := "TEXT", notnull := false,
        pkIndex := 0, defaultSql := none }]
    fks := #[]
    indexes := #[] }


/-- Real constraints: an inline `UNIQUE`, a named `CONSTRAINT ... CHECK`,
    an unnamed inline `CHECK`, and a table-level `UNIQUE (sku, qty)`. -/
private def realTable : RawTable :=
  { name := "real_constraints"
    createSql :=
      "CREATE TABLE real_constraints (\n" ++
      "  id INTEGER PRIMARY KEY,\n" ++
      "  sku TEXT NOT NULL UNIQUE,\n" ++
      "  qty INT NOT NULL CHECK (qty > 0),\n" ++
      "  grade TEXT,\n" ++
      "  CONSTRAINT grade_range CHECK (grade IN ('a','b')),\n" ++
      "  CONSTRAINT sku_qty_uq UNIQUE (sku, qty)\n" ++
      ")"
    columns := #[
      { name := "id", declType := "INTEGER", notnull := true, pkIndex := 1,
        defaultSql := none },
      { name := "sku", declType := "TEXT", notnull := true, pkIndex := 0,
        defaultSql := none },
      { name := "qty", declType := "INT", notnull := true, pkIndex := 0,
        defaultSql := none },
      { name := "grade", declType := "TEXT", notnull := false, pkIndex := 0,
        defaultSql := none }]
    fks := #[]
    indexes := #[
      { name := "uq_grade", isUnique := true, origin := "c",
        isPartial := false, columns := #[some "grade"] },
      { name := "sqlite_autoindex_real_constraints_2", isUnique := true,
        origin := "u", isPartial := false,
        columns := #[some "sku", some "qty"] },
      { name := "sqlite_autoindex_real_constraints_1", isUnique := true,
        origin := "u", isPartial := false, columns := #[some "sku"] }] }

def testImportNotCarried : IO Unit := do
  let raw : RawSchema :=
    { tables := #[phantomTable, realTable], views := #[], triggers := #[],
      indexes := #["uq_grade"] }
  let plan := planOf "adv" "Adv" raw
  let names := plan.notCarried.map fun e => (e.kind, e.name)
  -- No phantom: a `check_digit` column, a `'UNIQUE and CHECK'` default, a
  -- `"CHECK"` identifier and a comment must not invent constraints.
  check (!names.contains ("unique constraint", "phantom"))
    "phantom table must not report a UNIQUE constraint"
  check (!names.contains ("check", "phantom"))
    "phantom table must not report a CHECK constraint"
  check (plan.notCarried.all fun e => !e.name.startsWith "phantom(")
    "phantom table must not report any UNIQUE constraint by columns"
  -- Real constraints are still reported, now named by column list.
  check (names.contains ("unique constraint", "real_constraints(sku)"))
    "inline UNIQUE is reported by column"
  check (names.contains ("unique constraint", "real_constraints(sku, qty)"))
    "table-level UNIQUE is reported by column list"
  -- `origin = "c"` is a CREATE INDEX: reported once, as an index.
  check (!names.contains ("unique constraint", "real_constraints(grade)"))
    "a CREATE UNIQUE INDEX is not double-reported as a UNIQUE constraint"
  check (names.contains ("index", "uq_grade")) "the unique index is reported"
  check ((plan.notCarried.find? fun e => e.name == "uq_grade").any fun e =>
      (e.reason.splitOn "UNIQUE").length > 1)
    "a UNIQUE index says so in its reason"
  -- CHECKs: the named one by name, the unnamed one counted on the table.
  check (names.contains ("check", "real_constraints.grade_range"))
    "a CONSTRAINT-named CHECK is reported by name"
  check ((plan.notCarried.find? fun e =>
      e.kind == "check" && e.name == "real_constraints").any fun e =>
      (e.reason.splitOn "1 unnamed").length > 1)
    "the unnamed CHECK is reported with a count"

/-- A column named `rec` (or a Lean modifier keyword) cannot become a
    field symbol: the derive would fail with an unattributed kernel or
    parser error. The importer skips it by name, like a BLOB. -/
def testImportUnusableNames : IO Unit := do
  let t : RawTable :=
    { name := "widget"
      createSql := "CREATE TABLE widget (id INTEGER PRIMARY KEY, rec TEXT NOT NULL, safe TEXT)"
      columns := #[
        { name := "id", declType := "INTEGER", notnull := true, pkIndex := 1, defaultSql := none },
        { name := "rec", declType := "TEXT", notnull := true, pkIndex := 0, defaultSql := none },
        { name := "safe", declType := "TEXT", notnull := false, pkIndex := 0, defaultSql := none }]
      fks := #[]
      indexes := #[] }
  let plan := planOf "wn" "Wn" { tables := #[t], views := #[], triggers := #[], indexes := #[] }
  check ((plan.tables.map (·.table)) == #["widget"]) "the table still imports"
  let skipped := (plan.tables.find? (·.table == "widget")).map fun tp =>
    (tp.skippedColumns.map (·.1)).toList
  check (skipped == some ["rec"]) s!"rec is skipped by name, got {repr skipped}"
  check ((plan.tables.find? (·.table == "widget")).any fun tp =>
      (tp.skippedColumns.find? (·.1 == "rec")).any fun (_, r) =>
        (r.splitOn "field symbol").length > 1)
    "the skip reason says why"


/-- Issue #65: a SQLite declared type is interpolated into the generated
    Lean — and SQLite lets a quoted identifier carry arbitrary text. The
    payload below once closed the `Scalars.lean` doc comment and compiled
    as top-level Lean (`def Docbase.pwn : Nat := 137`). Generated Lean
    must now render only the normalized affinity; the raw type survives
    as inert data in `import-report.json` and `IMPORT.md`. -/
def testImportHostileDeclType : IO Unit := do
  let payload := "x]-/ def pwn : Nat := 137 /-"
  let t : RawTable :=
    { name := "doc"
      createSql :=
        "CREATE TABLE doc (id INTEGER PRIMARY KEY, body \"x]-/ def pwn : Nat := 137 /-\")"
      columns := #[
        { name := "id", declType := "INTEGER", notnull := true, pkIndex := 1,
          defaultSql := none },
        { name := "body", declType := payload, notnull := false, pkIndex := 0,
          defaultSql := none }]
      fks := #[]
      indexes := #[] }
  let plan := planOf "docbase" "Docbase"
    { tables := #[t], views := #[], triggers := #[], indexes := #[] }
  -- The column still imports: a text newtype with the (bogus) declared type.
  let body := (plan.tables.find? (·.table == "doc")).bind fun tp =>
    tp.fields.find? (·.column == "body")
  check (body.any fun f => match f.mapping with | .newtype _ => true | _ => false)
    "the hostile column still imports as a text newtype"
  -- Generated Lean: no attacker code, no unbalanced comment, and only the
  -- affinity label where the declared type used to sit.
  let files := renderFiles plan "." "doc.db" "doc.db" "test"
  let some scalars := (files.find? (·.1 == "Docbase/Scalars.lean")).map (·.2)
    | throw <| IO.userError "FAIL: Scalars.lean was generated"
  check ((scalars.splitOn "def pwn").length == 1) "no injected declaration in Scalars.lean"
  check ((scalars.splitOn "137").length == 1) "no attacker tokens in Scalars.lean"
  check ((scalars.splitOn "]-/").length == 1) "no comment-closer payload in Scalars.lean"
  check ((scalars.splitOn "/-").length == (scalars.splitOn "-/").length)
    "the generated block comments stay balanced"
  check ((scalars.splitOn "(NUMERIC affinity). Identity validator").length > 1)
    "the doc comment carries the affinity, not the raw type"
  -- The raw declared type is still reported, as inert data.
  let some md := (files.find? (·.1 == "IMPORT.md")).map (·.2)
    | throw <| IO.userError "FAIL: IMPORT.md was generated"
  check ((md.splitOn payload).length > 1) "the raw declared type stays in IMPORT.md"
  let some json := (files.find? (·.1 == "import-report.json")).map (·.2)
    | throw <| IO.userError "FAIL: import-report.json was generated"
  check ((json.splitOn payload).length > 1) "the raw declared type stays in import-report.json"
  -- Normal types still read naturally.
  let clean : RawTable :=
    { name := "plain"
      createSql := "CREATE TABLE plain (id INTEGER PRIMARY KEY, note VARCHAR(20))"
      columns := #[
        { name := "id", declType := "INTEGER", notnull := true, pkIndex := 1,
          defaultSql := none },
        { name := "note", declType := "VARCHAR(20)", notnull := false, pkIndex := 0,
          defaultSql := none }]
      fks := #[]
      indexes := #[] }
  let plan2 := planOf "docbase" "Docbase"
    { tables := #[clean], views := #[], triggers := #[], indexes := #[] }
  let files2 := renderFiles plan2 "." "doc.db" "doc.db" "test"
  let some scalars2 := (files2.find? (·.1 == "Docbase/Scalars.lean")).map (·.2)
    | throw <| IO.userError "FAIL: Scalars.lean was generated for the clean table"
  check ((scalars2.splitOn "(TEXT affinity). Identity validator").length > 1)
    "a VARCHAR column reads as TEXT affinity"
  check ((scalars2.splitOn "VARCHAR(20)").length == 1)
    "even a benign declared type stays out of generated Lean"
/-- Issue #66, revisited against Lean v4.36.0: a column name can still be
    carried as a guillemet-quoted binder when only the bare spelling is a
    token (`suffices`, `using`, `forall`, v4.35.0's `recall` and
    `monotonicity_by`, v4.36.0's `declare_decidable_int_quantifiers`, and
    term tokens such as `meta` and `matches` that earlier releases emitted
    bare), is refused only when even the
    quoted binder clashes in the kernel (`mk`, `noConfusion`, `ctorIdx`),
    and words that were once refused wholesale but compile bare on this
    toolchain (`type`) come through as plain binders. Each refusal or
    quoting decision was verified by scratch-compiling the candidate as a
    structure field under `deriving LeanDb.Entity`. -/
def testImportHostileNames : IO Unit := do
  let col (n : String) : RawColumn :=
    { name := n, declType := "TEXT", notnull := false, pkIndex := 0, defaultSql := none }
  let t : RawTable :=
    { name := "hostile"
      createSql :=
        "CREATE TABLE hostile (id INTEGER PRIMARY KEY, suffices TEXT, using TEXT, \
type TEXT, mk TEXT, noConfusion TEXT, ctorIdx TEXT, toCtorIdx TEXT, ok TEXT, \
recall TEXT, monotonicity_by TEXT, declare_decidable_int_quantifiers TEXT, \
meta TEXT, matches TEXT)"
      columns := #[
        { name := "id", declType := "INTEGER", notnull := true, pkIndex := 1,
          defaultSql := none },
        col "suffices", col "using", col "type", col "mk", col "noConfusion",
        col "ctorIdx", col "toCtorIdx", col "ok", col "recall", col "monotonicity_by",
        col "declare_decidable_int_quantifiers", col "meta", col "matches"]
      fks := #[]
      indexes := #[] }
  let plan := planOf "hn" "Hn" { tables := #[t], views := #[], triggers := #[], indexes := #[] }
  let some tp := plan.tables.find? (·.table == "hostile")
    | throw <| IO.userError "FAIL: hostile table planned"
  check ((tp.skippedColumns.map (·.1)).toList ==
      ["mk", "noConfusion", "ctorIdx", "toCtorIdx"])
    s!"only the kernel-clashing names are skipped, got {repr tp.skippedColumns.toList}"
  check (tp.skippedColumns.all fun (_, r) => (r.splitOn "kernel").length > 1)
    "each skip reason names the kernel collision"
  check ((tp.fields.map (·.column)).toList ==
      ["suffices", "using", "type", "ok", "recall", "monotonicity_by",
       "declare_decidable_int_quantifiers", "meta", "matches"])
    "token and ordinary names are still carried"
  let files := renderFiles plan "." "h.db" "h.db" "test"
  let some entities := (files.find? (·.1 == "Hn/Entities.lean")).map (·.2)
    | throw <| IO.userError "FAIL: Entities.lean was generated"
  for n in ["mk", "noConfusion", "ctorIdx", "toCtorIdx"] do
    check ((entities.splitOn n).length == 1)
      s!"Entities.lean never mentions refused name {n}"
  check ((entities.splitOn "  «suffices» : ").length > 1)
    "the token name suffices is emitted guillemet-quoted"
  check ((entities.splitOn "  «using» : ").length > 1)
    "the token name using is emitted guillemet-quoted"
  check ((entities.splitOn "  «recall» : ").length > 1)
    "the v4.35.0 token name recall is emitted guillemet-quoted"
  check ((entities.splitOn "  «monotonicity_by» : ").length > 1)
    "the v4.35.0 token name monotonicity_by is emitted guillemet-quoted"
  check ((entities.splitOn "  «declare_decidable_int_quantifiers» : ").length > 1)
    "the v4.36.0 token name declare_decidable_int_quantifiers is emitted guillemet-quoted"
  check ((entities.splitOn "  «meta» : ").length > 1)
    "the term token meta is emitted guillemet-quoted"
  check ((entities.splitOn "  «matches» : ").length > 1)
    "the term token matches is emitted guillemet-quoted"
  check ((entities.splitOn "  type : Option HostileType").length > 1)
    "type is emitted as a plain binder (no over-refusal, no over-quoting)"
  check ((entities.splitOn "  ok : Option HostileOk").length > 1)
    "the ordinary column is emitted as a plain identifier"

/-- Issue #67: `WITHOUT ROWID` is a token decision over `bareWords`, not
    a raw DDL substring — a string default containing the phrase must not
    exclude a perfectly importable rowid table, while a real WITHOUT
    ROWID table is still refused. -/
def testImportWithoutRowidPhrase : IO Unit := do
  let phrase : RawTable :=
    { name := "note"
      createSql :=
        "CREATE TABLE note (\n" ++
        "  id INTEGER PRIMARY KEY,\n" ++
        "  tag TEXT DEFAULT 'WITHOUT ROWID' -- WITHOUT ROWID\n" ++
        ")"
      columns := #[
        { name := "id", declType := "INTEGER", notnull := true, pkIndex := 1,
          defaultSql := none },
        { name := "tag", declType := "TEXT", notnull := false, pkIndex := 0,
          defaultSql := some "'WITHOUT ROWID'" }]
      fks := #[]
      indexes := #[] }
  let real : RawTable :=
    { name := "w"
      createSql := "CREATE TABLE w (a TEXT) WITHOUT ROWID"
      columns := #[{ name := "a", declType := "TEXT", notnull := false,
                     pkIndex := 0, defaultSql := none }]
      fks := #[]
      indexes := #[] }
  let plan := planOf "wr" "Wr"
    { tables := #[phrase, real], views := #[], triggers := #[], indexes := #[] }
  check ((plan.tables.map (·.table)) == #["note"])
    "a string default containing the phrase does not exclude the table"
  let skipped := plan.skippedTables.filter (·.1 == "w")
  check (skipped.size == 1) "a real WITHOUT ROWID table is still skipped"
  check (skipped.any fun (_, r) => (r.splitOn "WITHOUT ROWID").length > 1)
    "the skip reason still says WITHOUT ROWID"

/-- Issue #68: a column targeted by two single-column foreign keys
    cannot carry a typed reference — a `Ref` points at only one parent,
    and typing the first silently lost the second. It is imported as
    Int64 with the targets named in `notCarried`; a single-FK column
    still types as `Ref`. -/
private def fkRow (fromCol toTable : String) (gid : Nat) : RawFk :=
  { groupId := gid, fromCol, toTable, toCol := some "id",
    onUpdate := "RESTRICT", onDelete := "RESTRICT", matchClause := "NONE" }

private def dualFkParent : RawTable :=
  { name := "parent"
    createSql := "CREATE TABLE parent (id INTEGER PRIMARY KEY, name TEXT)"
    columns := #[
      { name := "id", declType := "INTEGER", notnull := true, pkIndex := 1,
        defaultSql := none },
      { name := "name", declType := "TEXT", notnull := false, pkIndex := 0,
        defaultSql := none }]
    fks := #[]
    indexes := #[] }

private def dualFkOther : RawTable :=
  { name := "other"
    createSql := "CREATE TABLE other (id INTEGER PRIMARY KEY, tag TEXT)"
    columns := #[
      { name := "id", declType := "INTEGER", notnull := true, pkIndex := 1,
        defaultSql := none },
      { name := "tag", declType := "TEXT", notnull := false, pkIndex := 0,
        defaultSql := none }]
    fks := #[]
    indexes := #[] }

/-- The issue's dual_fk fixture: `pid` carries two single-column FKs. -/
private def dualFkTable : RawTable :=
  { name := "dual_fk"
    createSql :=
      "CREATE TABLE dual_fk (id INTEGER PRIMARY KEY, pid INTEGER, \
FOREIGN KEY (pid) REFERENCES parent(id), FOREIGN KEY (pid) REFERENCES other(id))"
    columns := #[
      { name := "id", declType := "INTEGER", notnull := true, pkIndex := 1,
        defaultSql := none },
      { name := "pid", declType := "INTEGER", notnull := false, pkIndex := 0,
        defaultSql := none }]
    fks := #[fkRow "pid" "parent" 0, fkRow "pid" "other" 1]
    indexes := #[] }

/-- A column with exactly one single-column FK keeps its typed `Ref`. -/
private def singleFkTable : RawTable :=
  { name := "single"
    createSql :=
      "CREATE TABLE single (id INTEGER PRIMARY KEY, pid INTEGER, \
FOREIGN KEY (pid) REFERENCES parent(id))"
    columns := #[
      { name := "id", declType := "INTEGER", notnull := true, pkIndex := 1,
        defaultSql := none },
      { name := "pid", declType := "INTEGER", notnull := false, pkIndex := 0,
        defaultSql := none }]
    fks := #[fkRow "pid" "parent" 0]
    indexes := #[] }

def testImportDualFk : IO Unit := do
  let plan := planOf "df" "Df"
    { tables := #[dualFkParent, dualFkOther, dualFkTable, singleFkTable],
      views := #[], triggers := #[], indexes := #[] }
  let pid := (plan.tables.find? (·.table == "dual_fk")).bind fun tp =>
    tp.fields.find? (·.column == "pid")
  check (pid.any fun f => f.mapping == Mapping.int64)
    "the dual-FK column is imported as Int64, not Ref"
  check (pid.any fun f => f.notes.any fun n =>
      (n.splitOn "parent").length > 1 && (n.splitOn "other").length > 1)
    "the field note names both FK targets"
  let nc := plan.notCarried.filter fun e =>
    e.kind == "foreign-key" && e.name == "dual_fk.pid"
  check (nc.size == 1) "the untyped FKs are reported by name in notCarried"
  check (nc.any fun e =>
      (e.reason.splitOn "parent").length > 1 && (e.reason.splitOn "other").length > 1)
    "the notCarried reason names both targets"
  let spid := (plan.tables.find? (·.table == "single")).bind fun tp =>
    tp.fields.find? (·.column == "pid")
  check (spid.any fun f => f.mapping == Mapping.ref "parent" "Parent")
    "a single single-column FK still types the column as Ref"

 

/-- Issue 85: the report's survival claims ("remains in the adopted
    database file") die at the example's own V1 rebuild — a rebuild drops
    the table's uncarried indexes and leaves views referencing it broken.
    The claims must be qualified, and the entries must name their tables
    so `migrate status` can warn by name. -/
def testImportSurvivalClaims : IO Unit := do
  let orders : RawTable :=
    { name := "orders"
      createSql :=
        "CREATE TABLE orders (id INTEGER PRIMARY KEY, customer_id INTEGER, item TEXT, qty INT)"
      columns := #[
        { name := "id", declType := "INTEGER", notnull := true, pkIndex := 1, defaultSql := none },
        { name := "customer_id", declType := "INTEGER", notnull := false,
          pkIndex := 0, defaultSql := none },
        { name := "item", declType := "TEXT", notnull := true, pkIndex := 0, defaultSql := none },
        { name := "qty", declType := "INT", notnull := true, pkIndex := 0, defaultSql := none }]
      fks := #[]
      indexes := #[{ name := "idx_orders_customer", isUnique := false, origin := "c",
                     isPartial := false, columns := #[some "customer_id"] }] }
  let raw : RawSchema :=
    { tables := #[orders],
      views := #[("big_orders", "CREATE VIEW big_orders AS SELECT * FROM orders WHERE qty > 10")],
      triggers := #[], indexes := #["idx_orders_customer"] }
  let plan := planOf "legacy" "Legacy" raw
  let viewEntry := plan.notCarried.find? (·.kind == "view")
  let ixEntry := plan.notCarried.find? (·.kind == "index")
  check (viewEntry.any (·.reason.contains "until a rebuild")) "view survival claim is qualified"
  check (viewEntry.any (·.owners == #["orders"])) "the view is attributed to the table it references"
  check (ixEntry.any (·.reason.contains "until a rebuild")) "index survival claim is qualified"
  check (ixEntry.any (·.owners == #["orders"])) "the index is attributed to its table"
  -- the report JSON (and the MD, which renders the same reasons) carry
  let j := reportJson plan "examples/import-fixture/legacy.db" "data/legacy.db"
  let entries := (j.getObjValAs? (Array Lean.Json) "notCarried").toOption.getD #[]
  let tablesOf := fun (kind : String) =>
    match entries.find? (fun e => (e.getObjValAs? String "kind").toOption == some kind) with
    | some e => (e.getObjValAs? (Array Lean.Json) "tables").toOption
    | none => none
  let hasOrders := fun (ts? : Option (Array Lean.Json)) =>
    (ts?.getD #[]).any fun t => (t.getStr?).toOption == some "orders"
  let md := importMd plan "examples/import-fixture/legacy.db" "data/legacy.db"
  check ((md.splitOn "until a rebuild drops or rewrites").length > 1)
    "IMPORT.md carries the qualified claims"

end Importer
