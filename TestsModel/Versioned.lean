import TestsModel.VersionedTypes
import TestsModel.Twin
import LeanDb.Typed.Gate

/-! `deriving Versioned` (LDB-2) at run time, in memory and on SQLite:

1. a database written by the `V1` binary (`v1` rows only) is opened by the current binary
   (`v1 | v2`): the gate restamps the `versioned:` shape (append-only), historical rows decode
   as `.v1` and read through the total `latest`, and new writes are `v2` (`T.store`), decoded
   strictly against `v2`'s schema;
2. a stored version this binary does not know (`v3`, written by a newer binary) is a
   `versioned.unknown_version` decode failure, never a value: in memory the fault carries that
   code, and on SQLite the `DbFault.corruption` names it, so `DbFault.isVersionAhead` tells it
   apart from a corrupt row;
3. the gate refuses, as `gate.versioned_tag_changed`, every schema that drops, reshapes or
   renames a published version, or replaces the versioned column by a plain one; at compile
   time, `versioned_snapshot%` checks the same rule against a frozen shape. -/

namespace VersionedFixture
open LeanDb.Model
open TestsModel (fail check)

namespace V1
native_schema% S := Note
end V1
native_schema% S := Note
namespace Dropped
native_schema% S := Note
end Dropped
namespace Edited
native_schema% S := Note
end Edited
namespace Renamed
native_schema% S := Note
end Renamed
namespace Unversioned
native_schema% S := Note
end Unversioned

/-! The compile-time gate: the current shape extends what `V1` published, and is itself the
frozen snapshot (`fixtures/model/EditedVersion.lean` edits it and must fail). -/
versioned_snapshot% StoredBody := "versioned:v1=96a07ec07e5a87fb"
versioned_snapshot% StoredBody := "versioned:v1=96a07ec07e5a87fb,v2=0d8470355df3e327"

-- `versioned_snapshot%` refuses a shape that does not extend the frozen one.
/--
error: gate.versioned_tag_changed: VersionedFixture.Dropped.StoredBody: the database stores published versions [v2] that this binary does not declare (it declares [v1]). A published version is never removed; if this binary is older than the database (a rollback), the gate does not open a database at a newer schema, and processes already running read those rows as `versioned.unknown_version` (current shape: versioned:v1=96a07ec07e5a87fb)
-/
#guard_msgs in
versioned_snapshot% Dropped.StoredBody := "versioned:v1=96a07ec07e5a87fb,v2=0d8470355df3e327"

#guard (LeanDb.Entity.spec Note).columns.toList.map (fun c => (c.name, c.sqlType == .text, c.nullable, c.shape)) ==
  [("title", true, false, none), ("body", true, false, some currentShape), ("draft", true, true, some currentShape)]

private def typeIdOf (T : Type) [Ontology.HasTypeId T] : Ontology.TypeId := Ontology.HasTypeId.typeId (α := T)

private def must {α} (label : String) : Except String α → IO α
  | .ok value => pure value
  | .error why => throw (IO.userError s!"{label}: {why}")

private def expect (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError s!"versioned: {label}")

private def refOf (T : Type) [Ontology.HasTypeId T] (key : String) : IO (Ref T) :=
  match Ref.parse (T := T) key with
  | .ok ref => pure ref
  | .error _ => throw (IO.userError s!"ref {key}")

def helloV1 : BodyV1 := ⟨"hello"⟩
def releaseNotes : Body := ⟨"release notes", .markdown, ["v2"]⟩
def outline : Body := ⟨"outline", .plain, []⟩
def v3Json : String := "{\"tag\":\"v3\",\"value\":{\"body\":{\"text\":\"from the future\"}}}"

/-! ## The append-only rule itself -/

/-- A one-column table `note(body)` whose column has the declared `shape`. -/
private def shapeTable (shape : String) : LeanDb.TableSpec :=
  { name := "note", columns := #[{ LeanDb.columnSpec "body" String with shape := some shape }] }

private def gateRules : IO Unit := do
  let ext := LeanDb.VersionedShape.extends
  expect (ext "versioned:v1=a" "versioned:v1=a" matches .ok ()) "same shape"
  expect (ext "versioned:v1=a" "versioned:v1=a,v2=b" matches .ok ()) "appending v2"
  expect (ext "versioned:v1=a,v2=b" "versioned:v1=a,v2=b,v3=c" matches .ok ()) "appending v3"
  expect (ext "versioned:v1=a,v2=b" "versioned:v1=x,v2=b" matches .error _) "mutating v1"
  expect (ext "versioned:v1=a,v2=b" "versioned:v1=a,v2=x" matches .error _) "mutating v2"
  expect (ext "versioned:v1=a,v2=b" "versioned:v1=a" matches .error _) "dropping v2"
  expect (ext "versioned:v1=a,v2=b" "versioned:v1=b" matches .error _) "dropping v1"
  expect (ext "versioned:v1=a,v2=b" "versioned:v1=b,v2=a" matches .error _) "reordering"
  expect (ext "versioned:v1=a" "versioned:v2=a" matches .error _) "a shape must start at v1"
  expect (ext "versioned:v1=a" "wire:{}" matches .error _) "not a versioned shape"
  expect (LeanDb.VersionedShape.tagChange? (some "versioned:v1=a") (some "versioned:v1=a,v2=b")).isNone
    "an append is no tag change"
  expect (LeanDb.VersionedShape.tagChange? (some "wire:{}") (some "wire:{\"x\":1}")).isNone
    "a non-versioned column is not the versioned rule's business"
  expect (LeanDb.VersionedShape.tagChange? (some "versioned:v1=a") (some "wire:{}")).isSome
    "a versioned column replaced by a plain one"
  -- The messages say what happened: an edited version, or a binary older than the database.
  let message := fun (old new : String) => match ext old new with | .error why => why | .ok () => ""
  expect ((message "versioned:v1=a,v2=b" "versioned:v1=a" |>.splitOn "rollback").length > 1)
    "a dropped newest version reads as a possible rollback"
  expect ((message "versioned:v1=a" "versioned:v1=x" |>.splitOn "declare the new shape as the next version").length > 1)
    "an edited version says how to evolve"
  -- The gate's classifier, on stored and declared schemas that differ only in one shape.
  let table := shapeTable
  let classify := fun (old new : String) =>
    (LeanDb.Gate.classify { specs := [table new] } [table old] [table new] []).findings.toList
  expect (classify "versioned:v1=a" "versioned:v1=a,v2=b" |>.isEmpty) "classify: append"
  for (old, new, label) in [("versioned:v1=a,v2=b", "versioned:v1=b", "dropping v1"),
      ("versioned:v1=a,v2=b", "versioned:v1=c,v2=b", "mutating v1"),
      ("versioned:v1=a,v2=b", "versioned:v1=b,v2=a", "reordering")] do
    match classify old new with
    | [finding@(.versionedTagChanged "note" "note" "body" _)] =>
        expect (finding.code == "gate.versioned_tag_changed" &&
          (finding.render.splitOn "gate.versioned_tag_changed").length > 1) s!"classify render: {label}"
    | other => throw (IO.userError s!"classify {label}: {other.map (·.render)}")
  -- An existing column cannot start storing versioned values in place: its rows carry no
  -- tags. Refused by the classifier itself, so a table a declared fill rewrites (which
  -- `planMigration` copies without a shape check) is refused too.
  for old in ["wire:{}", ""] do
    let oldSpec : LeanDb.TableSpec :=
      { name := "note", columns := #[{ LeanDb.columnSpec "body" String with
          shape := if old.isEmpty then none else some old }] }
    match (LeanDb.Gate.classify { specs := [shapeTable "versioned:v1=a"] } [oldSpec]
        [shapeTable "versioned:v1=a"] []).findings.toList with
    | [finding@(.unsupported _ why)] =>
        expect (finding.code == "gate.unsupported" && (why.splitOn "version tags").length > 1)
          s!"plain → versioned: {why}"
    | other => throw (IO.userError s!"plain → versioned from {old}: {other.map (·.render)}")
  -- `leandb migrate` plans with the same rule.
  expect (LeanDb.planMigration [table "versioned:v1=a"] [table "versioned:v1=a,v2=b"] matches .ok _)
    "planMigration restamps an append"
  match LeanDb.planMigration [table "versioned:v1=a,v2=b"] [table "versioned:v1=c,v2=b"] with
  | .error why => expect ((why.splitOn "gate.versioned_tag_changed").length > 1) s!"planMigration message: {why}"
  | .ok _ => throw (IO.userError "planMigration accepted an edited published version")

/-! ## In memory -/

/-- The rows of entity `source`, read by the binary whose entity is `target` (the same table
after an upgrade): the in-memory store is keyed by entity identity, and does not follow a
migration, so the new optional `draft` column is added as the gate adds it (`none`). The
stored `body` JSON is untouched: the upgrade itself never rewrites a versioned value. -/
private def upgrade (store : Memory.Store) (source target : Ontology.TypeId) : Memory.Store :=
  let move := fun (id : Ontology.TypeId) => if id == source then target else id
  let none := (Ontology.Wire.codec (α := Option StoredBody)).encode Option.none
  { store with
    rows := store.rows.map fun (key, json) =>
      if key.entity == source then ({ key with entity := target }, json.setObjVal! "draft" none)
      else (key, json)
    next := store.next.map fun (id, n) => (move id, n) }

private def memory : IO Unit := do
  -- The `V1` binary writes a `v1` row.
  let .ok (_, store) := Memory.run (V1.addNote "first" helloV1) | throw (IO.userError "memory: V1 insert")
  let store := upgrade store (typeIdOf V1.Note) (typeIdOf Note)
  let first ← refOf Note "1"
  -- The current binary reads it as `.v1`, and through `latest`.
  let .ok (some stored, _) := Memory.run (noteBody first) store | throw (IO.userError "memory: v1 read")
  expect (stored == .v1 helloV1 && stored.version == 1) "memory: a historical row decodes as .v1"
  -- New writes are `v2`.
  let .ok (second, store) := Memory.run (addNote "second" releaseNotes (draft := some outline)) store
    | throw (IO.userError "memory: v2 insert")
  let .ok (some stored, _) := Memory.run (noteBody second) store | throw (IO.userError "memory: v2 read")
  expect (stored == .v2 releaseNotes && stored.version == 2) "memory: new writes are v2"
  let .ok (bodies, _) := Memory.run latestBodies store | throw (IO.userError "memory: latest")
  expect (bodies == [("first", ⟨"hello", .plain, []⟩), ("second", releaseNotes)]) "memory: latest"
  -- The row JSON holds the tagged wire form.
  let json := store.rows.find? (·.1.id == "2") |>.map (·.2.getObjValD "body" |>.compress)
  expect (json == some (wire (.v2 releaseNotes))) s!"memory: stored body {json}"
  -- A stored `v3` (written by a newer binary) is `versioned.unknown_version`.
  let .ok future := Lean.Json.parse v3Json | throw (IO.userError "v3 json")
  let rolledBack := { store with rows := store.rows.map fun (key, json) =>
    (key, if key.id == "1" then json.setObjVal! "body" future else json) }
  match Memory.run (noteBody first) rolledBack with
  | .error (.decode errors) =>
      expect (errors.first.code == Versioned.unknownVersionCode) s!"memory: v3 code {errors.first.code}"
  | .error fault => throw (IO.userError s!"memory: v3 fault {fault.code}")
  | .ok _ => throw (IO.userError "memory: a v3 row was read as a value")
  IO.println "versioned values in memory: historical v1 rows, v2 writes, latest, unknown v3 PASS"

/-! ## On SQLite -/

/-- The raw stored text of one column of row `id`. -/
private def stored (column : String) (id : Int64) : LeanDb.Db String :=
  LeanDb.untrackedSqlite fun db => do
    let stmt ← db.prepare s!"SELECT {LeanDb.quoteIdent column} FROM \"note\" WHERE id = ?"
    stmt.bindInt64 1 id
    if ← stmt.step then stmt.columnText 0 else return ""

private def overwrite (column text : String) (id : Int64) : LeanDb.Db Unit :=
  LeanDb.untrackedSqlite fun db => do
    let stmt ← db.prepare s!"UPDATE \"note\" SET {LeanDb.quoteIdent column} = ? WHERE id = ?"
    stmt.bindText 1 text
    stmt.bindInt64 2 id
    stmt.exec

private def readBody (id : Int64) : LeanDb.Db (Except LeanDb.DbFault (Except LeanDb.Native.StorageFault (Option StoredBody))) := do
  let .ok ref := LeanDb.Native.idToRef (T := Note) ⟨id⟩ | fail "ref"
  LeanDb.Native.runQuery (s := S) (noteBody.withResources noteBody.Requirements.infer ref)

private def refused (conn : LeanDb.Conn) (label : String) (target : LeanDb.Gate.Target) : IO Unit := do
  match ← LeanDb.Gate.check conn target [] with
  | .ok (.refused findings) =>
      let columns := findings.filterMap fun
        | .versionedTagChanged "Note" "note" column _ => some column
        | _ => none
      expect (columns == ["body", "draft"] && findings.length == 2 &&
          findings.all (·.code == "gate.versioned_tag_changed"))
        s!"{label}: {(LeanDb.Gate.Status.refused findings).render}"
      expect (((LeanDb.Gate.Status.refused findings).render.splitOn "gate.versioned_tag_changed").length > 2)
        s!"{label}: the refusal names the code"
  | .ok status => throw (IO.userError s!"{label}: accepted\n{status.render}")
  | .error e => throw (IO.userError s!"{label}: {e}")

private def sqlite : IO Unit := do
  IO.FS.createDirAll ".lake/ddd-m2-scratch"
  let nonce ← IO.monoNanosNow
  let path : System.FilePath := s!".lake/ddd-m2-scratch/leandb-versioned-{nonce}.sqlite"
  -- 1. The `V1` binary: one `v1` row, through the model program.
  match ← LeanDb.withDb path (LeanDb.IsSchema.specs V1.S) do
    let .ok (.ok _) ← LeanDb.Native.runCommand (s := V1.S)
        (V1.addNote.withResources V1.addNote.Requirements.infer "first" helloV1)
      | fail "V1 insert"
    check ((← stored "body" 1) == (Ontology.Wire.codec.encode (V1.StoredBody.v1 helloV1)).compress) "V1 stored text"
  with
  | .error e => throw (IO.userError s!"seed: {e}")
  | .ok () => pure ()
  -- 2. The upgrade only appends `v2`: a restamp and a new nullable column, no migration.
  let target := LeanDb.Gate.Target.ofSchema S
  let raw ← match ← LeanDb.openDbRaw path with
    | .ok conn => pure conn
    | .error e => throw (IO.userError s!"raw: {e}")
  match ← LeanDb.Gate.check raw target [] with
  | .ok (.pending plan) =>
      expect (plan.steps.contains "restamp shape of \"note\".\"body\"" &&
        plan.steps.contains "add column \"note\".\"draft\"") s!"upgrade steps {plan.steps}"
  | .ok status => throw (IO.userError s!"upgrade:\n{status.render}")
  | .error e => throw (IO.userError s!"upgrade check: {e}")
  -- A schema that dropped `v1` entirely is refused before anything is applied.
  match ← LeanDb.Gate.check raw (LeanDb.Gate.Target.ofSchema Unversioned.S) [] with
  | .ok (.refused [.versionedTagChanged "Note" "note" "body" _]) => pure ()
  | .ok status => throw (IO.userError s!"unversioned before upgrade:\n{status.render}")
  | .error e => throw (IO.userError s!"unversioned check: {e}")
  let conn ← match ← LeanDb.Gate.openDb path target [] with
    | .ok (conn, .applied ..) => pure conn
    | .ok _ => throw (IO.userError "the upgrade did not apply")
    | .error e => throw (IO.userError s!"upgrade: {e}")
  match ← LeanDb.DbM.run conn (show LeanDb.Db Unit from do
    -- 3. The historical row decodes as `.v1` and reads through `latest`.
    let .ok (.ok (some (.v1 body))) ← readBody 1 | fail "a v1 row after the upgrade"
    check (body == helloV1) "the v1 payload"
    -- 4. New writes are `v2`; the stored text is the tagged canonical JSON.
    let .ok (.ok _) ← LeanDb.Native.runCommand (s := S)
        (addNote.withResources addNote.Requirements.infer "second" releaseNotes (some outline))
      | fail "v2 insert"
    check ((← stored "body" 2) == wire (.v2 releaseNotes) && (← stored "draft" 2) == wire (.v2 outline))
      "v2 stored text"
    let .ok (.ok (some (.v2 body))) ← readBody 2 | fail "a v2 row"
    check (body == releaseNotes) "the v2 payload"
    let .ok (.ok bodies) ← LeanDb.Native.runQuery (s := S)
        (latestBodies.withResources latestBodies.Requirements.infer) | fail "latest"
    check (bodies == [("first", ⟨"hello", .plain, []⟩), ("second", releaseNotes)]) "latest on SQLite"
    -- 5. `v2` rows are decoded strictly against `v2`'s schema.
    overwrite "body" "{\"tag\":\"v2\",\"value\":{\"body\":{\"text\":\"x\"}}}" 2
    match ← readBody 2 with
    | .error fault@(.corruption message) =>
        check (message.startsWith "note.body:" && (message.splitOn "decode.missing_field").length > 1 &&
          !fault.isVersionAhead) s!"v2 strict decode: {message}"
    | _ => fail "a v1-shaped payload under the v2 tag was read as a value"
    -- 6. A `v3` row (a newer binary wrote it; this one was rolled back).
    overwrite "body" v3Json 1
    match ← readBody 1 with
    | .error fault@(.corruption message) =>
        check (message.startsWith "note.body:" && (message.splitOn Versioned.unknownVersionCode).length > 1 &&
          fault.isVersionAhead) s!"v3 is a version-ahead fault naming versioned.unknown_version: {message}"
    | _ => fail "a v3 row was read as a value"
  ) with
  | .error e => throw (IO.userError e.message)
  | .ok () => pure ()
  -- 7. Against the database at `v1, v2`: every in-place edit is refused by the gate.
  refused conn "dropping v2" (LeanDb.Gate.Target.ofSchema Dropped.S)
  refused conn "editing v1's payload" (LeanDb.Gate.Target.ofSchema Edited.S)
  refused conn "renaming v1's payload" (LeanDb.Gate.Target.ofSchema Renamed.S)
  refused conn "replacing the versioned column" (LeanDb.Gate.Target.ofSchema Unversioned.S)
  match ← LeanDb.Gate.check conn target [] with
  | .ok .upToDate => pure ()
  | .ok status => throw (IO.userError s!"after the refusals:\n{status.render}")
  | .error e => throw (IO.userError s!"final check: {e}")
  IO.println "versioned values on SQLite: append-only upgrade, historical v1 rows, strict v2, unknown v3, gate refusals PASS"

def run : IO Unit := do
  gateRules
  memory
  sqlite

end VersionedFixture
