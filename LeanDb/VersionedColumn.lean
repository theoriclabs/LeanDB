import LeanDb.Model.Versioned
import LeanDb.Migrate

/-! # The native column of a `deriving Versioned` value (LDB-2)

Internal: a dependency of the canonical path (`deriving Versioned` + `native_schema%`), not an
authoring surface. `LeanDb.Native` and `LeanDb.Postgres` import it.

A `deriving Versioned` value is stored as ONE JSON TEXT column of its `Wire` form, decoded
through the same codec on every read, exactly like any structured value
(`LeanDb.Native.storageColCodec`), with one difference: the column's declared shape is the
type's `versioned:v1=<schema-hash>,…` (`LeanDb.Model.VersionedStorage`), not `wire:<schema>`.
`native_schema%` uses this codec for every field (and `Option` field) of a versioned type, so
the schema fingerprint records each published version's hash, and the gate
(`LeanDb.Gate`, `LeanDb.Postgres.Migration`) lets the type gain versions while refusing any
edit to a published one (`gate.versioned_tag_changed`).

A stored version tag this binary does not know decodes to `versioned.unknown_version`. On
SQLite and PostgreSQL the read fault is a `DbFault.corruption` whose message names the column
and that code; `DbFault.isVersionAhead` tells it apart from a corrupt row.

`versioned_snapshot% T := "versioned:…"` checks the same rule at compile time against a frozen
snapshot of `T`'s shape (`#versioned_shape T` prints the current one). -/

namespace LeanDb

/-- The column of a `deriving Versioned` value: the canonical JSON TEXT of its storage codec,
decoded through the same codec on every read (a refused value is a decode failure naming its
validation codes, e.g. `versioned.unknown_version`), with the versioned shape. The encoding
and decoding are exactly `LeanDb.Native.storageColCodec`'s; only the shape differs. -/
@[reducible] instance versionedColCodec [LeanDb.Model.VersionedStorage α] [codec : LeanDb.Model.StorageCodec α] :
    ColCodec α where
  sqlType := .text
  toCol := fun value => .text (codec.codec.encode value).compress
  fromCol := fun col => do
    let text ← fromCol (α := String) col
    let json ← (Lean.Json.parse text).mapError fun why => s!"stored value is not JSON: {why}"
    (codec.codec.decode json).mapError fun errors =>
      String.intercalate ", " (errors.toList.map (·.code))
  shape := some (LeanDb.Model.VersionedStorage.shape α)

namespace VersionedColumn
open Lean Elab Command Meta

private unsafe def evalShapeUnsafe (type : Expr) : TermElabM String := do
  let shape ← mkAppOptM ``LeanDb.Model.VersionedStorage.shape #[some type, none]
  Meta.evalExpr String (mkConst ``String) shape

@[implemented_by evalShapeUnsafe]
private opaque evalShape (type : Expr) : TermElabM String

/-- The current `versioned:` shape of `type` (it must derive `Versioned`). -/
def currentShape (type : Term) : CommandElabM (Name × String) := liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo type
  let ty := mkConst name
  unless (← synthInstance? (mkApp (mkConst ``LeanDb.Model.VersionedStorage) ty)).isSome do
    throwErrorAt type "{name} has no versioned storage; declare it with `deriving Versioned`"
  return (name, ← evalShape ty)

/-- `#versioned_shape T` prints `T`'s current shape, to freeze with `versioned_snapshot%`. -/
syntax (name := versionedShapeCmd) "#versioned_shape " ident : command

@[command_elab versionedShapeCmd]
def elabVersionedShape : CommandElab := fun stx => do
  let `(#versioned_shape $type:ident) := stx | throwUnsupportedSyntax
  let (name, shape) ← currentShape type
  logInfo m!"{name}: {shape}"

/-- `versioned_snapshot% T := "versioned:v1=…,…"`: the compile-time gate. Fails with
`gate.versioned_tag_changed` unless `T`'s current shape extends the frozen snapshot (every
published version keeps its schema hash; versions are only appended). -/
syntax (name := versionedSnapshotCmd) "versioned_snapshot% " ident " := " str : command

@[command_elab versionedSnapshotCmd]
def elabVersionedSnapshot : CommandElab := fun stx => do
  let `(versioned_snapshot% $type:ident := $snapshot:str) := stx | throwUnsupportedSyntax
  let (name, shape) ← currentShape type
  match VersionedShape.extends snapshot.getString shape with
  | .ok () => pure ()
  | .error why =>
      throwErrorAt snapshot "{versionedTagChangedCode}: {name}: {why} (current shape: {shape})"

end VersionedColumn
end LeanDb
