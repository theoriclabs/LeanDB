import TestsEngine.Migrations

/-! Storage edge cases: SQL quoting, zero-field entities, BLOB decode errors,
UNIQUE/FK constraint classification, non-finite REALs. -/

open LeanDb

private def quoteDbPath : System.FilePath := ".lake" / "leandb_test_quote.sqlite"

def testSqlQuoting : IO Unit := do
  if ← quoteDbPath.pathExists then IO.FS.removeFile quoteDbPath
  let quoted : TableSpec := ⟨"odd\"table",
    #[col "odd\"column" .text (enum := some #["it's"])], #[], none⟩
  discard <| expectOk (← withDb quoteDbPath [quoted] (pure ()))
    "quoted SQL identifiers and enum values"
  let db ← SQLite.open quoteDbPath
  db.exec "INSERT INTO \"odd\"\"table\" (\"odd\"\"column\") VALUES ('it''s')"

private def emptyDbPath : System.FilePath := ".lake" / "leandb_test_empty.sqlite"

def testEmptyEntity : IO Unit := do
  if ← emptyDbPath.pathExists then IO.FS.removeFile emptyDbPath
  let stored ← expectOk (← withDb emptyDbPath [Entity.spec Marker] do
    let row ← insert Marker {}
    update row {}) "zero-field insert and update"
  check (stored.id.toInt64 == 1) "zero-field entity gets a row identity"
  discard <| expectOk (← withDb emptyDbPath [Entity.spec Marker] do delete stored.id)
    "zero-field delete"

private def blobDbPath : System.FilePath := ".lake" / "leandb_test_blob.sqlite"

/-- A BLOB is a decode failure like any other bad value: typed, and naming
    the column it came from. -/
private def expectBlobDecode (r : Except DbError Unit) (context : String) : IO Unit := do
  expectErr r "decode" context
  match r with
  | .error e =>
      check (e.message == "author.name: BLOB columns are not supported")
        s!"{context}: decode error names the table and field, got {e}"
  | .ok _ => pure ()

/-- Only raw SQL can plant a BLOB in a typed column, so the fixture goes in
    behind the typed layer — then every read path must refuse it the same
    way. -/
def testBlobColumn : IO Unit := do
  if ← blobDbPath.pathExists then IO.FS.removeFile blobDbPath
  discard <| expectOk (← withDb blobDbPath schema do
    let a ← insert Author ⟨"Ada", 36⟩
    discard <| insert Book ⟨"Notes", a.ref, none⟩) "seed before planting a BLOB"
  let db ← SQLite.open blobDbPath
  db.exec "UPDATE author SET name = x'414243'"
  expectBlobDecode (← withDb blobDbPath schema do
    discard <| get (α := Author) ⟨1⟩) "get over a BLOB column"
  expectBlobDecode (← withDb blobDbPath schema do
    discard <| select [Author] (fun _ => true)) "unfiltered select over a BLOB column"
  expectBlobDecode (← withDb blobDbPath schema do
    discard <| select [Author] (fun a => a.val.age ≥ 1)) "filtered select over a BLOB column"
  expectBlobDecode (← withDb blobDbPath schema do
    discard <| select [Book, Author] (fun (b, a) => b.val.author == a.ref))
    "joined select over a BLOB column"

private def uniqDbPath : System.FilePath := ".lake" / "leandb_test_unique.sqlite"

/-- The `duplicate` classification depends on SQLite's message text (see
    `constraintError`); pin it so a re-wording fails here, not in the field. -/
def testUniqueConstraint : IO Unit := do
  if ← uniqDbPath.pathExists then IO.FS.removeFile uniqDbPath
  discard <| expectOk (← withDb uniqDbPath schema do
    discard <| insert Author ⟨"Ada", 36⟩) "seed before the unique index"
  let db ← SQLite.open uniqDbPath
  db.exec "CREATE UNIQUE INDEX u_author_name ON author(name)"
  expectErr (← withDb uniqDbPath schema do discard <| insert Author ⟨"Ada", 41⟩)
    "duplicate" "uniqueness violation is typed, not a raw sqlite error"

/-- A column literally named `foreign key` — legal as the escaped Lean
    field «foreign key», and the one name that puts the FK classifier's
    bare substring inside a UNIQUE-violation message. -/
structure FkName where
  «foreign key» : String
  deriving Repr, LeanDb.Entity

private def fkDbPath : System.FilePath := ".lake" / "leandb_test_fk_name.sqlite"

/-- `constraintError` must match SQLite's full FK phrase, not any
    occurrence of "foreign key": a UNIQUE violation on the column above
    reads "UNIQUE constraint failed: fk_name.foreign key" and must stay
    `.duplicate`, not become `.missingRef`. -/
def testConstraintClassify : IO Unit := do
  if ← fkDbPath.pathExists then IO.FS.removeFile fkDbPath
  discard <| expectOk (← withDb fkDbPath [Entity.spec FkName] do
    discard <| insert FkName ⟨"same"⟩) "seed before the unique index"
  let db ← SQLite.open fkDbPath
  db.exec "CREATE UNIQUE INDEX u_fk_name_fk ON \"fk_name\" (\"foreign key\")"
  expectErr (← withDb fkDbPath [Entity.spec FkName] do discard <| insert FkName ⟨"same"⟩)
    "duplicate" "a UNIQUE violation on «foreign key» is .duplicate, not .missingRef"
private def nanDbPath : System.FilePath := ".lake" / "leandb_test_nan.sqlite"

/-- A NaN Float has no SQLite representation: bound, it becomes NULL, so a
    NOT NULL REAL column failed with a misleading constraint error and a
    nullable one silently reads back `none`. The bind boundary refuses it
    by name instead. -/
def testNanReal : IO Unit := do
  if ← nanDbPath.pathExists then IO.FS.removeFile nanDbPath
  let nan : Float := 0.0 / 0.0
  let r ← withDb nanDbPath schema do
    discard <| insert Author ⟨"Ada", 36⟩
    discard <| insert Book ⟨"NaN", ⟨1⟩, some nan⟩
  expectErr r "sqlite" "NaN into a REAL column is refused at the bind boundary"
  match r with
  | .error e =>
      check ((e.message.splitOn "NaN").length > 1) s!"the refusal names NaN, got {e.message}"
  | .ok _ => pure ()
  let count ← withDb nanDbPath schema do
    return (← select [Book] (fun _ => true)).size
  check ((← expectOk count "rows after the refused NaN write") == 0)
    "nothing was stored for the refused write"

def testInfReal : IO Unit := do
  if ← nanDbPath.pathExists then IO.FS.removeFile nanDbPath
  -- the bind boundary refuses infinities like NaN (issue: Infinity
  -- binds, stores, and then leaves every JSON surface as the string
  -- "Infinity")
  let r ← withDb nanDbPath schema do
    discard <| insert Author ⟨"Ada", 36⟩
    discard <| insert Book ⟨"Inf", ⟨1⟩, some (1.0 / 0.0)⟩
  expectErr r "sqlite" "Infinity into a REAL column is refused at the bind boundary"
  -- the JSON decode boundary refuses non-finite REALs too (a raw 1e999
  -- overflows to inf; Lean renders non-finite floats as strings, so the
  -- column would stop being a REAL the moment it is read back)
  let realSpec := (Entity.spec Book).columns.getD 2 default
  check (((Col.fromJson realSpec (Lean.Json.num 1e999)).toOption.map (·.describe)) == none)
    "a JSON 1e999 for a REAL column is refused"
  check (((Col.fromJson realSpec (Lean.Json.str "Infinity")).isOk == false)
    && ((Col.fromJson realSpec (Lean.Json.str "-Infinity")).isOk == false))
    "the Infinity strings are not REALs"
  check (((fromCol (α := Float) (.real (1.0 / 0.0))).isOk == false)
    && ((fromCol (α := Float) (.real (0.0 / 0.0))).isOk == false))
    "the Float codec refuses non-finite stored values"
