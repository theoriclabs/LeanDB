import LeanDb.Model.Filter

namespace LeanDb.Model

open Ontology

namespace View

/-- `view%` can expose any column that deliberately supplies a wire codec.
    Domain metadata on the original type takes precedence when available. -/
scoped instance (priority := low) [Wire T] : FieldType T := ⟨.value, {}⟩

scoped instance (priority := low) : Repr (Ref T) :=
  ⟨fun ref _ => repr (ref.scope.value, ref.key)⟩

end View

/-- The declared reference type determines whether a target projection is optional. -/
inductive ViewJoin (U B : Type) : Type → Type → Type where
  | required : ViewJoin U B (Ref U) B
  | optional : ViewJoin U B (Option (Ref U)) (Option B)

def ViewJoin.ref : ViewJoin U B V C → V → Option (Ref U)
  | .required, ref => some ref
  | .optional, ref => ref

def ViewJoin.project : ViewJoin U B V C → Option B → Option C
  | .required, target => target
  | .optional, target => some target

/-- A view row is assembled from the row ID and individually evidenced fields.
    The row constructor never receives the complete entity. -/
inductive ViewProjection (resources : StorageResources) {T : Type} (storage : resources.entity T) :
    Type → Type 1 where
  | pure : A → ViewProjection resources storage A
  | apply : ViewProjection resources storage (A → B) → ViewProjection resources storage A →
      ViewProjection resources storage B
  | id : ViewProjection resources storage (Ref T)
  | column [Wire V] (path : FieldPath T V) (witness : resources.column storage path) :
      ViewProjection resources storage V

def ViewProjection.field {resources : StorageResources} {storage : resources.entity T}
    (path : FieldPath T V) [DeclaredQueryColumn path] [Wire V]
    [HasColumnResource resources T V storage path] : ViewProjection resources storage V :=
  .column path HasColumnResource.witness

def ViewProjection.get {resources : StorageResources} {storage : resources.entity T}
    (id : Ref T) (value : T) : ViewProjection resources storage A → A
  | .pure a => a
  | .apply f a => f.get id value (a.get id value)
  | .id => id
  | @ViewProjection.column _ _ _ _ _ path _ => path.get value

/-- The to-one joins of a view, a heterogeneous list indexed by the curried row-constructor
type: the base projection yields `R = C₁ → C₂ → … → A`, and each leg supplies one `Cᵢ` from the
target its declared reference names. A `.required` leg (`Ref U`) is an INNER JOIN; an
`.optional` leg (`Option (Ref U)`) is a LEFT JOIN that supplies `Option B`. Filters, ordering
and the cursor belong to the base table, so each leg is at most one target row per base row.
Every backend lowers each leg's `ViewProjection` with its existing per-entity lowering. -/
inductive ViewJoins (resources : StorageResources) {T : Type} (storage : resources.entity T) :
    Type → Type → Type 1 where
  | done : ViewJoins resources storage A A
  | join {U V B C R A : Type} [Entity U] (targets : resources.entity U) (fk : FieldPath T V)
      (column : resources.column storage fk) (kind : ViewJoin U B V C)
      (target : ViewProjection resources targets B) (rest : ViewJoins resources storage R A) :
      ViewJoins resources storage (C → R) A

/-- One join leg through a declared reference field of the base entity, with the target's
storage and the key column's evidence from the resource family. -/
def ViewJoins.on {resources : StorageResources} {storage : resources.entity T} [Entity U]
    [targets : HasEntityResource resources U] (fk : FieldPath T V) [DeclaredQueryColumn fk]
    [HasColumnResource resources T V storage fk] (kind : ViewJoin U B V C)
    (target : ViewProjection resources targets.witness B) (rest : ViewJoins resources storage R A) :
    ViewJoins resources storage (C → R) A :=
  .join targets.witness fk HasColumnResource.witness kind target rest

end LeanDb.Model
