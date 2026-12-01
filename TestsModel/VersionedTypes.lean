import LeanDb.Model

/-! `deriving Versioned` (LDB-2) in the portable model: this module imports `LeanDb.Model`
only. A note's body is a persisted, evolving record: `v1` was plain text; the current binary
appends `v2` (text with a format and tags). Every declaration is checked here at compile time
(`#guard`, `#guard_msgs`); `TestsModel.Versioned` runs the same programs in memory and on
SQLite, across the upgrade, and through the schema gate. -/

namespace VersionedFixture
open LeanDb.Model

/-- Published `v1` payload. Frozen: never edited, only superseded. -/
structure BodyV1 where
  text : String
  deriving Domain

inductive Format where
  | plain | markdown
  deriving Domain

structure Body where
  text : String
  format : Format
  tags : List String
  deriving Domain

deriving instance BEq, Repr for BodyV1, Format, Body

/-! ## Before `v2`: the binary that wrote the first rows -/

namespace V1
inductive StoredBody where
  | v1 (body : BodyV1)
  deriving Versioned

def StoredBody.latest : StoredBody → BodyV1
  | .v1 body => body

structure Note where
  title : String
  body : StoredBody
  deriving Entity

def addNote (title : String) (body : BodyV1) : DB (Ref Note) :=
  Note.insert { title, body := StoredBody.store body }

derive_requirements addNote
end V1

/-! ## The current binary: `v2` appended -/

inductive StoredBody where
  | v1 (body : BodyV1)
  | v2 (body : Body)
  deriving Versioned

deriving instance BEq, Repr for StoredBody

/-- Exhaustive: adding `.v3` fails here until every older version maps forward. -/
def StoredBody.latest : StoredBody → Body
  | .v1 body => { text := body.text, format := .plain, tags := [] }
  | .v2 body => body

structure Note where
  title : String
  body : StoredBody
  /-- An optional stored version is a nullable column with the same shape. -/
  draft : Option StoredBody
  deriving Entity

def addNote (title : String) (body : Body) (draft : Option Body := none) : DB (Ref Note) :=
  Note.insert { title, body := StoredBody.store body, draft := draft.map StoredBody.store }

def noteBody (note : Ref Note) : Query (Option StoredBody) := do
  return (← Note.find note).map (·.body)

/-- Reads always go through the total `latest`. -/
def latestBodies : Query (List (String × Body)) := do
  return (← Note.select).map fun note => (note.title, note.body.latest)

derive_requirements addNote, noteBody, latestBodies

/-! ## Schemas the gate refuses against a database at `v1, v2` -/

/-! The newest published version dropped. -/
namespace Dropped
inductive StoredBody where
  | v1 (body : BodyV1)
  deriving Versioned

structure Note where
  title : String
  body : StoredBody
  draft : Option StoredBody
  deriving Entity
end Dropped

/-! `v1`'s payload type reshaped in place (a field added). -/
namespace Edited
structure BodyV1 where
  text : String
  lang : String
  deriving Domain

inductive StoredBody where
  | v1 (body : BodyV1)
  | v2 (body : VersionedFixture.Body)
  deriving Versioned

structure Note where
  title : String
  body : StoredBody
  draft : Option StoredBody
  deriving Entity
end Edited

/-! `v1`'s payload renamed (`body` ↦ `text`): stored JSON keys would no longer match. -/
namespace Renamed
inductive StoredBody where
  | v1 (text : BodyV1)
  | v2 (body : VersionedFixture.Body)
  deriving Versioned

structure Note where
  title : String
  body : StoredBody
  draft : Option StoredBody
  deriving Entity
end Renamed

/-! The versioned column replaced by a plain record. -/
namespace Unversioned
local instance : FieldType (Option Body) := ⟨.value, ⟨.none, false⟩⟩

structure Note where
  title : String
  body : Body
  draft : Option Body
  deriving Entity
end Unversioned

/-! ## The generated declarations -/

/-- The shape published by the `V1` binary, and the current one. Pinned: the hash function and
the schema encoding are part of every stored database's fingerprint. -/
def v1Shape : String := "versioned:v1=96a07ec07e5a87fb"
def currentShape : String := "versioned:v1=96a07ec07e5a87fb,v2=0d8470355df3e327"

#guard Versioned.tags StoredBody == ["v1", "v2"]
#guard Versioned.tags V1.StoredBody == ["v1"]
#guard VersionedStorage.shape V1.StoredBody == v1Shape
#guard VersionedStorage.shape StoredBody == currentShape
-- Appending `v2` keeps `v1`'s hash: the same payload schema, whatever the sum is called.
#guard (VersionedStorage.shape StoredBody).startsWith (VersionedStorage.shape V1.StoredBody ++ ",v2=")
#guard VersionedStorage.shape Dropped.StoredBody == v1Shape
#guard VersionedStorage.shape Edited.StoredBody != currentShape
#guard VersionedStorage.shape Renamed.StoredBody != currentShape

example : Versioned.Latest StoredBody = Body := rfl
example : Versioned.Latest V1.StoredBody = BodyV1 := rfl
example (body : Body) : StoredBody.store body = .v2 body := rfl
example (body : Body) : (Versioned.store body : StoredBody) = .v2 body := rfl
#guard StoredBody.version (.v1 ⟨"a"⟩) == 1
#guard Versioned.version (StoredBody.store ⟨"a", .plain, []⟩) == 2

-- The FNV-1a 64 reference vectors.
#guard Versioned.hex16 (Versioned.fnv1a64 "") == "cbf29ce484222325"
#guard Versioned.hex16 (Versioned.fnv1a64 "a") == "af63dc4c8601ec8c"
#guard Versioned.hex16 (Versioned.fnv1a64 "foobar") == "85944171f73967e8"

#guard Versioned.tagNumber? "v1" == some 1 && Versioned.tagNumber? "v12" == some 12
#guard Versioned.tagNumber? "v0" == none && Versioned.tagNumber? "v01" == none &&
  Versioned.tagNumber? "legacy" == none && Versioned.tagNumber? "v" == none

/-! ## The wire form -/

def wire (value : StoredBody) : String := (Ontology.Wire.codec.encode value).compress

def decodeText (text : String) : Ontology.Validation StoredBody := do
  match Lean.Json.parse text with
  | .ok json => Ontology.Wire.codec.decode json
  | .error _ => Ontology.Validation.fail "test.not_json"

def errorCode : Ontology.Validation α → String
  | .ok _ => "ok"
  | .error errors => errors.first.code

#guard wire (.v1 ⟨"hello"⟩) == "{\"tag\":\"v1\",\"value\":{\"body\":{\"text\":\"hello\"}}}"
#guard wire (StoredBody.store ⟨"hi", .markdown, ["x"]⟩) ==
  "{\"tag\":\"v2\",\"value\":{\"body\":{\"format\":\"markdown\",\"tags\":[\"x\"],\"text\":\"hi\"}}}"
-- A `v1` value written by the old binary decodes under the new one, as `.v1`.
#guard (decodeText ((Ontology.Wire.codec.encode (V1.StoredBody.v1 ⟨"hello"⟩)).compress)).toOption ==
  some (.v1 ⟨"hello"⟩)
#guard ((decodeText "{\"tag\":\"v1\",\"value\":{\"body\":{\"text\":\"hello\"}}}").map (·.latest)).toOption ==
  some ⟨"hello", .plain, []⟩
-- A version this binary does not know (written by a newer one, read after a rollback).
#guard errorCode (decodeText "{\"tag\":\"v3\",\"value\":{\"body\":{\"text\":\"x\"}}}") == Versioned.unknownVersionCode
#guard errorCode (decodeText "\"v7\"") == Versioned.unknownVersionCode
-- The `V1` binary reading a row the current one wrote.
#guard errorCode ((Ontology.Wire.codec (α := V1.StoredBody)).decode
  (Ontology.Wire.codec.encode (StoredBody.store ⟨"x", .plain, []⟩))) == Versioned.unknownVersionCode
#guard (match decodeText "{\"tag\":\"v3\",\"value\":{}}" with
  | .error errors => errors.first.params == [("actual", "v3"), ("known", "v1,v2")]
  | .ok _ => false)
-- A tag that is not a version is corrupt data, not a newer version.
#guard errorCode (decodeText "{\"tag\":\"legacy\",\"value\":{}}") == "decode.unknown_tag"
-- A known tag is decoded strictly against its own schema.
#guard errorCode (decodeText "{\"tag\":\"v2\",\"value\":{\"body\":{\"text\":\"x\"}}}") == "decode.missing_field"
#guard errorCode (decodeText "{\"tag\":\"v1\",\"value\":{\"body\":{\"text\":\"x\",\"lang\":\"en\"}}}") ==
  "decode.unknown_field"

/-! ## What `deriving Versioned` rejects -/

/--
error: deriving Versioned: the constructors must be v1 … vN, in order, each with one explicit payload (VersionedFixture.Legacy: constructor #1 is `legacy`, expected `v1`)
-/
#guard_msgs in
inductive Legacy where
  | legacy (x : Nat)
  deriving Versioned

/--
error: deriving Versioned: the constructors must be v1 … vN, in order, each with one explicit payload (VersionedFixture.Skipped: constructor #2 is `v3`, expected `v2`)
-/
#guard_msgs in
inductive Skipped where
  | v1 (x : Nat)
  | v3 (x : Nat)
  deriving Versioned

/--
error: deriving Versioned: the constructors must be v1 … vN, in order, each with one explicit payload (VersionedFixture.TwoPayloads: `v1` takes 2 payloads, expected exactly one)
-/
#guard_msgs in
inductive TwoPayloads where
  | v1 (x : Nat) (y : Nat)
  deriving Versioned

/--
error: deriving Versioned: the constructors must be v1 … vN, in order, each with one explicit payload (VersionedFixture.Bare: `v1` takes 0 payloads, expected exactly one)
-/
#guard_msgs in
inductive Bare where
  | v1
  deriving Versioned

/--
error: deriving Versioned: the constructors must be v1 … vN, in order, each with one explicit payload (VersionedFixture.Implicit: the payload of `v1` must be an explicit argument)
-/
#guard_msgs in
inductive Implicit where
  | v1 {x : Nat}
  deriving Versioned

/--
error: deriving Versioned: the constructors must be v1 … vN, in order, each with one explicit payload (VersionedFixture.Record: a structure has no version constructors)
-/
#guard_msgs in
structure Record where
  x : Nat
  deriving Versioned

/--
error: deriving Versioned: the payload of VersionedFixture.Secret.v1 (PasswordHash) has no `Ontology.Wire` instance; a stored version must be a wire value (`deriving Domain`, `represent`, or a scalar)
-/
#guard_msgs in
inductive Secret where
  | v1 (hash : PasswordHash)
  deriving Versioned

end VersionedFixture
