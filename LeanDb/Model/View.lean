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

end LeanDb.Model
