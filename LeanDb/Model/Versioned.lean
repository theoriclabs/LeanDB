import LeanDb.Model.Deriving

/-! # `Versioned`: persisted, evolving records as versioned sums (Crack B, LDB-2)

A value that is stored and whose shape will change over time is declared as a closed sum of
its published versions:

```
inductive StoredProfilerOutput where
  | v1 (output : ProfilerOutputV1)
  | v2 (output : ProfilerOutput)
  deriving Versioned

/-- Exhaustive: adding `.v3` fails here until every older version maps forward. -/
def StoredProfilerOutput.latest : StoredProfilerOutput → ProfilerOutput
  | .v1 o => { status := …, simulatorSha := o.simulatorVersion, profiles := o.profiles }
  | .v2 o => o
```

`deriving Versioned` checks that the constructors are exactly `v1 … vN`, in order, each with
one explicit, non-dependent payload whose type has `Ontology.Wire`, and generates:

* `Domain` and `Wire`: the payload-variant codec of `Deriving.deriveVariant`
  (`{"tag": "vK", "value": {<payload name>: …}}`), except that a well-formed version tag this
  binary does not know (`v3` read by a binary that knows `v1`, `v2`, e.g. after a rollback)
  decodes to `Validation.fail "versioned.unknown_version"`, never to a generic decode failure;
* `T.store : Latest → T` (always the newest constructor) and `T.version : T → Nat`;
* `instance : Versioned T` with `tags = ["v1", …, "vN"]`;
* `instance : VersionedStorage T`: the value is stored as ONE JSON TEXT column whose shape is
  `versioned:v1=<schema-hash>,…,vN=<schema-hash>` (`Versioned.shapeOf`). The schema gate
  (`LeanDb.Gate`) accepts a new shape only when it extends the stored one: every published tag
  keeps its hash and new tags are only appended. Anything else is `gate.versioned_tag_changed`.

The author writes `T.latest : T → Latest` by hand. It is not generated, so adding `.vN+1`
breaks the build until every older version maps forward, and a historical row can never turn
into a storage failure after an upgrade.

Portable: this module imports `LeanDb.Model.Deriving` (and through it `LeanOntology` and Lean)
only. The native column (`versioned:` shape) is `LeanDb.VersionedColumn`, imported by
`LeanDb.Native` and `LeanDb.Postgres`. -/

namespace LeanDb.Model
open Ontology

/-- A persisted domain sum of published versions `v1 … vN` (`deriving Versioned`). -/
class Versioned (T : Type) where
  /-- The payload of the newest version. -/
  Latest : Type
  /-- Always the newest constructor (generated as `T.store`). -/
  store : Latest → T
  /-- `K` for a value built with `vK`. -/
  version : T → Nat
  /-- `["v1", …, "vN"]`, frozen once released. -/
  tags : List String

/-- How a `deriving Versioned` value is stored: one JSON TEXT column of its `Wire` form whose
declared shape is `shape` (`versioned:v1=<schema-hash>,…`). Registered by `deriving Versioned`;
read by the native column codec (`LeanDb.VersionedColumn`) and so by the schema gate. -/
class VersionedStorage (T : Type) where
  shape : String

namespace Versioned

/-- The prefix of every versioned storage shape. -/
def shapePrefix : String := "versioned:"

/-- The validation code of a stored version tag this binary does not know. -/
def unknownVersionCode : String := "versioned.unknown_version"

/-- The gate's code for an edited, removed or reordered published version. -/
def tagChangedCode : String := "gate.versioned_tag_changed"

/-- `K` for a well-formed version tag `vK` (`K ≥ 1`, canonical decimal, no leading zero). -/
def tagNumber? (tag : String) : Option Nat :=
  match tag.toList with
  | 'v' :: first :: rest =>
    if first == '0' then none else JsonWire.decimalDigits? (first :: rest)
  | _ => none

/-- The tag `vK`. -/
def tagOf (version : Nat) : String := "v" ++ toString version

/-- 64-bit FNV-1a over the UTF-8 bytes of `text`. Plain `Nat` arithmetic, so every backend
(native and LeanJS) computes the same digest. A change detector, not a cryptographic hash. -/
def fnv1a64 (text : String) : Nat :=
  text.toUTF8.foldl (init := 14695981039346656037) fun hash byte =>
    ((hash ^^^ byte.toNat) * 1099511628211) % 18446744073709551616

/-- `n` as exactly 16 lowercase hexadecimal digits. -/
def hex16 (n : Nat) : String :=
  let digits := Nat.toDigits 16 (n % 18446744073709551616)
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

/-- The hash of one version's schema: its canonical JSON (`WireSchema.toJson`), FNV-1a. It
covers the payload's name, its type's identity and every nested field, transitively. -/
def schemaHash (schema : WireSchema) : String := hex16 (fnv1a64 schema.toJson.compress)

/-- The schema of one version as the codec declares it: the payload record. -/
def caseSchema (c : VariantCase T) : WireSchema := .record c.fields

/-- `versioned:v1=<hash>,…,vN=<hash>`, one entry per version, in order. -/
def shapeOf (cases : List (VariantCase T)) : String :=
  shapePrefix ++ String.intercalate "," (cases.map fun c => c.tag ++ "=" ++ schemaHash (caseSchema c))

/-- The tag of a stored value: the bare string form, or the `tag` of `{"tag", "value"}`. -/
def storedTag? (value : Lean.Json) : Option String :=
  match value with
  | .str tag => some tag
  | .obj _ => match value.getObjValD "tag" with
    | .str tag => some tag
    | _ => none
  | _ => none

/-- The codec `deriving Versioned` installs as `Wire`: the payload-variant codec
(`variantCodec`) of `cases`, except that a well-formed version tag outside `cases` (a newer
version than this binary knows) fails with `versioned.unknown_version`, naming the tag and
the known tags. Any other malformed value fails exactly as the variant codec does. -/
def codec (identity : TypeId) (cases : List (VariantCase T)) (encode : T → String × Option Lean.Json) :
    Codec T :=
  let inner := variantCodec identity cases encode
  { inner with
    decode := fun value => do
      if let some tag := storedTag? value then
        if (tagNumber? tag).isSome && !cases.any (·.tag == tag) then
          return ← Validation.fail unknownVersionCode [.key "tag"]
            [("actual", tag), ("known", String.intercalate "," (cases.map (·.tag)))]
      inner.decode value }

end Versioned

namespace Deriving
open Lean Meta Elab Command

/-- The diagnostic of a type whose constructors are not exactly `v1 … vN`. -/
def versionedShapeError (name : Lean.Name) (detail : String) : MessageData :=
  m!"deriving Versioned: the constructors must be v1 … vN, in order, each with one explicit \
payload ({name}: {detail})"

/-- `deriving Versioned` for one inductive `name`. -/
def deriveVersioned (name : Lean.Name) : CommandElabM Unit := do
  let env ← getEnv
  let info ← getConstInfoInduct name
  unless info.numParams == 0 && info.numIndices == 0 && info.levelParams.isEmpty do
    throwError "deriving Versioned supports only nondependent, monomorphic inductive types; {name} has parameters or indices"
  if isStructure env name then
    throwError (versionedShapeError name "a structure has no version constructors")
  if info.ctors.isEmpty then
    throwError (versionedShapeError name "no constructors")
  -- Shape first: names in order, one explicit non-dependent payload each.
  let mut payloads : Array (Lean.Name × String × Expr) := #[]
  for (ctorName, index) in info.ctors.zipIdx do
    let expected := Versioned.tagOf (index + 1)
    let actual := ctorName.getString!
    unless actual == expected do
      throwError (versionedShapeError name s!"constructor #{index + 1} is `{actual}`, expected `{expected}`")
    let ctor ← getConstInfoCtor ctorName
    unless ctor.numFields == 1 do
      throwError (versionedShapeError name s!"`{actual}` takes {ctor.numFields} payloads, expected exactly one")
    let (label, payload) ← liftTermElabM <| forallTelescopeReducing ctor.type fun args _ => do
      let decl ← args[0]!.fvarId!.getDecl
      unless decl.binderInfo.isExplicit do
        throwError (versionedShapeError name s!"the payload of `{actual}` must be an explicit argument")
      let payload ← instantiateMVars decl.type
      if payload.hasFVar || payload.hasMVar then
        throwError (versionedShapeError name s!"the payload of `{actual}` must not be dependent")
      let label := if decl.userName.hasMacroScopes || decl.userName.isAnonymous then "_1"
        else decl.userName.eraseMacroScopes.toString
      return (label, payload)
    payloads := payloads.push (ctorName, label, payload)
  -- Every payload is a wire value (value types of this module get one, as for any variant).
  let mut printed : Array (Lean.Name × String × String) := #[]
  for (ctorName, label, payload) in payloads do
    ensureWire payload (({} : NameSet).insert name)
    let hasWire ← liftTermElabM do
      return (← Meta.synthInstance? (mkApp (mkConst ``Ontology.Wire) payload)).isSome
    unless hasWire do
      let shown ← liftTermElabM do return (← ppExpr payload).pretty
      throwError "deriving Versioned: the payload of {ctorName} ({shown}) has no `Ontology.Wire` instance; \
a stored version must be a wire value (`deriving Domain`, `represent`, or a scalar)"
    let source ← liftTermElabM <| sourceOf (printable payload)
    printed := printed.push (ctorName, label, source)
  let ty := full name
  let identity := "{ packageName := \"domain\", name := " ++ quoted name.toString ++ " }"
  let codecOf := fun (type : String) => "(Ontology.Wire.codec (α := " ++ type ++ "))"
  let tags := (List.range printed.size).map fun i => quoted (Versioned.tagOf (i + 1))
  let cases := printed.toList.map fun (ctorName, label, type) =>
    "{ tag := " ++ quoted ctorName.getString! ++ ", fields := [(" ++ quoted label ++ ", " ++ codecOf type ++
      ".schema)], decode := fun payload => do let x ← Ontology.Codec.field " ++ quoted label ++ " " ++
      codecOf type ++ " payload; pure (" ++ full ctorName ++ " x) }"
  let encoders := printed.toList.map fun (ctorName, label, type) =>
    "| " ++ full ctorName ++ " x => (" ++ quoted ctorName.getString! ++ ", some (Lean.Json.mkObj [(" ++
      quoted label ++ ", " ++ codecOf type ++ ".encode x)]))"
  let versions := (List.range printed.size).zip printed.toList |>.map fun (i, (ctorName, _, _)) =>
    "| " ++ full ctorName ++ " _ => " ++ toString (i + 1)
  let (newest, _, latest) := printed.back!
  runCommand ("def " ++ full (name ++ `versionedCases) ++ " : List (LeanDb.Model.VariantCase " ++ ty ++ ") := [" ++
    String.intercalate ", " cases ++ "]")
  runCommand ("instance : LeanDb.Model.Domain " ++ ty ++ " := { typeId := " ++ identity ++ ", cases := [" ++
    String.intercalate ", " tags ++ "] }")
  -- A stored version is not edited through a form: no choice editor, unlike a plain variant.
  runCommand ("instance : LeanDb.Model.FieldType " ++ ty ++ " := ⟨.value, ⟨.none, true⟩⟩")
  -- An optional stored version (`profile : Option StoredProfilerOutput`) is an entity field too.
  runCommand ("instance : LeanDb.Model.FieldType (Option " ++ ty ++ ") := ⟨.value, ⟨.none, false⟩⟩")
  runCommand ("instance : Ontology.Wire " ++ ty ++ " := ⟨LeanDb.Model.Versioned.codec " ++ identity ++ " " ++
    full (name ++ `versionedCases) ++ " (fun value => match value with " ++ String.intercalate " " encoders ++ ")⟩")
  runCommand ("/-- The newest version (`" ++ newest.getString! ++ "`): how every new value is stored. -/\n" ++
    "def " ++ full (name ++ `store) ++ " : " ++ latest ++ " → " ++ ty ++ " := " ++ full newest)
  runCommand ("/-- `K` for a value stored as `vK`. -/\n" ++
    "def " ++ full (name ++ `version) ++ " : " ++ ty ++ " → Nat := fun value => match value with " ++
    String.intercalate " " versions)
  runCommand ("instance : LeanDb.Model.Versioned " ++ ty ++ " := { Latest := " ++ latest ++ ", store := " ++
    full (name ++ `store) ++ ", version := " ++ full (name ++ `version) ++ ", tags := [" ++
    String.intercalate ", " tags ++ "] }")
  runCommand ("instance : LeanDb.Model.VersionedStorage " ++ ty ++ " := ⟨LeanDb.Model.Versioned.shapeOf " ++
    full (name ++ `versionedCases) ++ "⟩")

initialize registerDerivingHandler ``LeanDb.Model.Versioned fun names => do
  for name in names do deriveVersioned name
  return true

end Deriving
end LeanDb.Model
