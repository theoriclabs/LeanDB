import LeanDb.Native.Witness
import LeanDb.Native.View
import LeanDb.Model.Request
import LeanDb.Typed.Link
import LeanDb.Typed.Constraint

/-! # Native hooks for the storage requests

The model's `T.insert`, `T.update`/`T.patch`, `T.delete`, `T.find`, `T.findBy`, `T.select`
and `Query.linkField` build `StorageRequest.insert/update/delete/find/findBy/select/linkField`.
The native interpreter (`LeanDb.Native.Interpreter`) lowers each request to one hook below,
on the exact `EntityStorage` the request carries.

- Declared unique conflicts are VALUES of the entity's own conflict type `C`:
  the native alternative is mapped to the request's `Constraint C` whose
  `identity` equals `storage.sourceUnique index` (the exact identity mapping).
- Everything else is a framework failure, a `StorageFault`. In a `Txn` the
  caller's `fault` aborts and rolls back the whole operation. Reads return it.
- Ids leave as model `Ref`s, and rows as `Row Scope T` through the trusted
  row constructor, after the live lookup in the same snapshot or transaction.
-/

namespace LeanDb.Native
open LeanDb

/-- Framework failures of the storage requests. None is a domain conflict. -/
inductive StorageFault where
  /-- A model `Ref` that names no native row id (or another scope). -/
  | invalidReference (why : String)
  /-- A stored id with no model `Ref` (corruption). -/
  | invalidIdentity (why : String)
  /-- A channel or payload outside the portable notification limits. -/
  | invalidNotification (why : String)
  | invalidQuery (why : String)
  /-- The value fails the entity's range/invariant check. -/
  | invalidRow (checks : List String)
  /-- A reference field names no row (`ON DELETE`/FK identity). -/
  | missingReference (constraint : ConstraintMetadata)
  /-- A delete is restricted by an inbound reference. -/
  | restricted (constraint : ConstraintMetadata)
  /-- A native unique the request did not declare (no `Constraint` with its identity). -/
  | unmappedConflict (constraint : ConstraintMetadata)
  /-- The row the step names is no longer there. -/
  | gone
  deriving Repr, BEq

/-- A stable machine code per alternative, for framework replies and logs. -/
def StorageFault.code : StorageFault → String
  | .invalidReference _ => "identity.invalid_reference"
  | .invalidIdentity _ => "storage.invalid_identity"
  | .invalidNotification _ => "storage.invalid_notification"
  | .invalidQuery _ => "storage.invalid_query"
  | .invalidRow _ => "storage.invalid_row"
  | .missingReference _ => "storage.missing_reference"
  | .restricted _ => "storage.restricted"
  | .unmappedConflict _ => "storage.unmapped_constraint"
  | .gone => "storage.gone"

/-- `StorageRequest.find`: the row with this identity, read in the enclosing snapshot or
    transaction. Reference validation is pure; an invalid or cross-scope reference is an
    error, never a different row. -/
def EntityStorage.find {s T Scope} [IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) (reference : Ontology.Ref T) :
    Except String (Read s (Option (LeanDb.Model.Row Scope T))) :=
  letI := storage.entity
  letI := storage.schema
  match refToId reference with
  | .error error => .error error
  | .ok id => .ok do
    let row ← Read.get T id
    return row.map (fun value => LeanDb.Model.Trusted.row reference value.val)

/-- The model row of a stored native row. -/
def EntityStorage.rowOf {s T Scope} [IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) (row : @Valid T storage.entity) :
    Except StorageFault (LeanDb.Model.Row Scope T) :=
  match idToRef (@Valid.id T storage.entity row) with
  | .ok reference => .ok (LeanDb.Model.Trusted.row reference (@Valid.val T storage.entity row))
  | .error why => .error (.invalidIdentity why)

/-- `StorageRequest.select`: every row, in id order. -/
def EntityStorage.select {s T Scope} [IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) :
    Read s (Except StorageFault (List (LeanDb.Model.Row Scope T))) :=
  letI := storage.entity
  letI := storage.schema
  do
    let rows ← Read.all (Query.from T)
    return rows.mapM (storage.rowOf (Scope := Scope))

open LeanDb.Model (ColFilter OrderSpec PageCursor PageResult QueryColumn Row maxPageLimit)

def EntityStorage.queryPage {s T Scope : Type} [IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) (filters : List (ColFilter (storageResources s) storage))
    (order : OrderSpec (storageResources s) storage) (limit : Nat) (cursor : Option PageCursor) :
    Read s (Except StorageFault (PageResult (Row Scope T))) :=
  letI := storage.entity
  letI := storage.schema
  match (ModelQuery.filters filters, ModelQuery.page order limit cursor) with
  | (.error why, _) | (_, .error why) => pure (.error (.invalidQuery why))
  | (.ok filters, .ok window) => do
    let limit := min limit maxPageLimit
    if limit == 0 then return .ok { rows := #[], nextCursor := none }
    let stored ← Read.columnQuery (.page window) filters
    return do
      let rows ← stored.mapM fun row => do
        let ref ← (idToRef row.id).mapError StorageFault.invalidIdentity
        return LeanDb.Model.Trusted.row ref row.val
      (PageResult.ofWindow limit rows (fun row => ModelQuery.cursor order row.value row.id.key))
        |>.mapError StorageFault.invalidQuery

/-- `StorageRequest.viewPage`: one statement selecting the base projection and every join
    leg's target projection, filtered and keyset-paged on the base table. -/
def EntityStorage.viewPage {s T R A : Type} [IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T)
    (projection : LeanDb.Model.ViewProjection (storageResources s) storage R)
    (joins : LeanDb.Model.ViewJoins (storageResources s) storage R A)
    (filters : List (ColFilter (storageResources s) storage))
    (order : OrderSpec (storageResources s) storage) (limit : Nat) (cursor : Option PageCursor) :
    Read s (Except StorageFault (PageResult A)) :=
  letI := storage.entity
  letI := storage.schema
  match ModelQuery.page order limit cursor with
  | .error why => pure (.error (.invalidQuery why))
  | .ok window =>
    match ModelQuery.viewRead projection joins filters (.window window) with
    | .error why => pure (.error (.invalidQuery why))
    | .ok query => do
      let limit := min limit maxPageLimit
      if limit == 0 then return .ok { rows := #[], nextCursor := none }
      let rows ← Read.viewQuery query
      return (ModelQuery.finishPage limit rows).mapError StorageFault.invalidQuery

/-- `StorageRequest.viewOne`: the first matching projected row by identity, in one statement
    (`ORDER BY id LIMIT 1`). -/
def EntityStorage.viewOne {s T R A : Type} [IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T)
    (projection : LeanDb.Model.ViewProjection (storageResources s) storage R)
    (joins : LeanDb.Model.ViewJoins (storageResources s) storage R A)
    (id : Option (Ontology.Ref T)) (filters : List (ColFilter (storageResources s) storage)) :
    Read s (Except StorageFault (Option A)) :=
  letI := storage.entity
  letI := storage.schema
  match id.mapM refToId with
  | .error why => pure (.error (.invalidReference why))
  | .ok rowId =>
    match ModelQuery.viewRead projection joins filters (.first (rowId.map (·.toInt64))) with
    | .error why => pure (.error (.invalidQuery why))
    | .ok query => do
      let rows : Array (ColumnQuery.Projected (Except String A)) ← Read.viewQuery query
      return (rows[0]?.mapM ColumnQuery.Projected.value).mapError StorageFault.invalidQuery

def EntityStorage.queryCount {s T : Type} [IsSchema s] (storage : EntityStorage s T)
    (filters : List (ColFilter (storageResources s) storage)) : Read s (Except StorageFault Nat) :=
  letI := storage.entity
  letI := storage.schema
  match ModelQuery.filters filters with
  | .error why => pure (.error (.invalidQuery why))
  | .ok filters => Except.ok <$> Read.columnQuery .count filters

def EntityStorage.queryDistinct {s T V : Type} [IsSchema s] (storage : EntityStorage s T)
    (column : QueryColumn (storageResources s) storage V)
    (filters : List (ColFilter (storageResources s) storage)) : Read s (Except StorageFault (Array V)) :=
  letI := storage.entity
  letI := storage.schema
  match (ModelQuery.filters filters, ModelQuery.checkColumn column) with
  | (.error why, _) | (_, .error why) => pure (.error (.invalidQuery why))
  | (.ok filters, .ok ()) => do
    let values ← Read.columnQuery (.distinct column.witness.column.field) filters
    return .ok (column.witness.column.valueType ▸ values)

/-- `StorageRequest.findBy`: one probe of the declared constraint's native unique index
    (single-field or composite), keyed by `lookup.encode value`. `key_agrees` makes
    that the native key of exactly the rows whose declared key is `value`. -/
def EntityStorage.findBy {s T K Scope} [IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) {key : LeanDb.Model.UniqueKey T K}
    (lookup : UniqueStorage storage key) (value : K) :
    Read s (Except StorageFault (Option (LeanDb.Model.Row Scope T))) :=
  letI := storage.entity
  letI := storage.unique
  letI := storage.schema
  do
    match ← Read.findBy T lookup.index (lookup.encode value) with
    | none => return .ok none
    | some row => return (storage.rowOf (Scope := Scope) row).map some

/-- The request's declared conflict for a native alternative, by exact identity. -/
def EntityStorage.conflictOf {s T C ε σ} [IsSchema s] (storage : EntityStorage s T)
    (conflicts : List (LeanDb.Model.Constraint C)) (fault : StorageFault → ε)
    (index : @LeanDb.Unique T storage.entity storage.unique) : Txn σ s ε C :=
  match conflicts.find? (fun constraint => constraint.identity == storage.sourceUnique index) with
  | some constraint => Txn.pure constraint.publicFailure
  | none =>
      Txn.throw (fault (.unmappedConflict
        (@Unique.metadata T storage.entity storage.unique storage.indexes index)))

/-- `StorageRequest.insert`, through `Txn.insertUnique`. A declared unique conflict is
    returned as `.error c` and writes nothing; a missing reference aborts. -/
def EntityStorage.insert {s T C ε σ} [IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) (value : T) (conflicts : List (LeanDb.Model.Constraint C))
    (fault : StorageFault → ε) : Txn σ s ε (Except C (Ontology.Ref T)) :=
  letI := storage.entity
  letI := storage.indexes
  letI := storage.unique
  letI := storage.foreignKey
  letI := storage.schema
  do
    let checked ← (LeanDb.Entity.check T value).orAbort (fun why => fault (.invalidRow why.names))
    match ← Txn.insertUnique checked (fun key => fault (.missingReference (ForeignKey.metadata key))) with
    | .ok row =>
        let reference ← (idToRef row.id).orAbort (fun why => fault (.invalidIdentity why))
        return .ok reference
    | .error index => return .error (← storage.conflictOf conflicts fault index)

/-- The stored columns whose value `patch` changes on `live`, among the fields it
    names. Only constraints over these can newly conflict. -/
def EntityStorage.changedFields {s T} [IsSchema s] (storage : EntityStorage s T)
    (names : List String) (old new : T) : @Fields T storage.entity :=
  letI := storage.entity
  ⟨fun field => names.contains (Entity.fieldName field) &&
    @toCol _ (Entity.codec field) (Entity.get field old) != @toCol _ (Entity.codec field) (Entity.get field new)⟩

/-- Re-read the row in the admitted writer, apply the change,
    and write only the columns whose value changed (`Txn.patch`). Only constraints
    that touch a changed column are checked; a clash is `.error c` and writes
    nothing. The successful result records whether a row was written. -/
def EntityStorage.updateTracked {s T C ε σ Scope} [IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) (row : LeanDb.Model.Row Scope T) (patch : LeanDb.Model.Change T)
    (conflicts : List (LeanDb.Model.Constraint C)) (fault : StorageFault → ε) :
    Txn σ s ε (Except C Bool) :=
  letI := storage.entity
  letI := storage.indexes
  letI := storage.unique
  letI := storage.foreignKey
  letI := storage.schema
  do
    let id ← (refToId row.id).orAbort (fun why => fault (.invalidReference why))
    let some live ← Txn.get T id | Txn.throw (fault .gone)
    let next := patch.apply live.val
    let changed := storage.changedFields patch.fields live.val next
    unless (Entity.fields (α := T)).any changed.mem do return .ok false
    let checked ← (LeanDb.Entity.check T next).orAbort (fun why => fault (.invalidRow why.names))
    match ← Txn.patch T live changed checked with
    | .ok _ => return .ok true
    | .error .gone => Txn.throw (fault .gone)
    | .error (.invalid why) => Txn.throw (fault (.invalidRow why.names))
    | .error (.missingRef key) => Txn.throw (fault (.missingReference (ForeignKey.metadata key.fk)))
    | .error (.duplicate index _) => return .error (← storage.conflictOf conflicts fault index.ix)

/-- `StorageRequest.update` on the live row. -/
def EntityStorage.update {s T C ε σ Scope} [IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) (row : LeanDb.Model.Row Scope T) (patch : LeanDb.Model.Change T)
    (conflicts : List (LeanDb.Model.Constraint C)) (fault : StorageFault → ε) :
    Txn σ s ε (Except C Unit) :=
  (·.map (fun _ => ())) <$> storage.updateTracked row patch conflicts fault

/-- `StorageRequest.delete`: inbound references declared to cascade (model
    `constraint Loan.removeWithBook : cascade book`, or native `cascade%`)
    are deleted with the row; a restricting one (e.g. `Loan.member`) aborts. -/
def EntityStorage.delete {s T ε σ Scope} [IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) (row : LeanDb.Model.Row Scope T) (fault : StorageFault → ε) :
    Txn σ s ε Unit :=
  letI := storage.entity
  letI := storage.schema
  letI := storage.referencedBy
  do
    let id ← (refToId row.id).orAbort (fun why => fault (.invalidReference why))
    match ← Txn.delete T id with
    | .ok _ => pure ()
    | .error .gone => Txn.throw (fault .gone)
    | .error (.restricted key _) => Txn.throw (fault (.restricted (ReferencedBy.metadata key.val)))

/-- `StorageRequest.lockRows`: deduplicate and sort `ids` by ascending numeric id, then
    read each existing row under the enclosing `BEGIN IMMEDIATE` writer transaction. -/
def EntityStorage.lockRows {s T ε σ Scope} [IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) (ids : List (Ontology.Ref T)) (fault : StorageFault → ε) :
    Txn σ s ε (List (LeanDb.Model.Row Scope T)) :=
  letI := storage.entity
  letI := storage.schema
  do
    let parsed ← ids.mapM fun ref => do
      let id ← (refToId ref).orAbort (fun why => fault (.invalidReference why))
      return (id, ref)
    let ordered := (parsed.eraseDupsBy fun a b => a.1 == b.1).mergeSort fun a b =>
      a.1.toInt64 ≤ b.1.toInt64
    let mut rows : List (LeanDb.Model.Row Scope T) := []
    for (id, ref) in ordered do
      if let some valid ← Txn.ofRead (Read.get T id) then
        rows := LeanDb.Model.Trusted.row ref valid.val :: rows
    return rows.reverse

/-- `StorageRequest.claimNext`: read the first row in ascending numeric id order under
    the enclosing `BEGIN IMMEDIATE` writer transaction. -/
def EntityStorage.claimNext {s T Scope} [IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) :
    Read s (Except StorageFault (Option (LeanDb.Model.Row Scope T))) :=
  letI := storage.entity
  letI := storage.schema
  do
    match ← Read.first (LeanDb.Query.from T) (LeanDb.Query.exact_from T) with
    | none => return .ok none
    | some row => return (storage.rowOf (Scope := Scope) row).map some

/-- `StorageRequest.claimNextWhere`: read the first row in ascending numeric id order whose
    column `column` equals `expected`, under the enclosing `BEGIN IMMEDIATE` writer transaction. -/
def EntityStorage.claimNextWhere {s T V Scope} [IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) {path : Ontology.FieldPath T V}
    (column : ColumnEvidence storage path) (expected : V) :
    Read s (Except StorageFault (Option (LeanDb.Model.Row Scope T))) :=
  letI := storage.entity
  letI := storage.schema
  let f : LeanDb.Entity.Field T := column.column.field
  let v : LeanDb.Entity.fieldTy f := column.column.valueType.symm ▸ expected
  let col : Pred.Col [T] (LeanDb.Entity.fieldTy f) (LeanDb.Entity.codec f) :=
    Pred.Col.here (F := LeanDb.Entity.Field T) (α := T) (ts := []) f
  let q : LeanDb.Query s [T] (Stored T) := { LeanDb.Query.from (s := s) T with pred := Pred.eq col .eq v }
  do
    unless ((LeanDb.Entity.codec f).toSql? v).isSome do return .ok none
    match ← Read.first q rfl with
    | none => return .ok none
    | some row => return (storage.rowOf (Scope := Scope) row).map some

end LeanDb.Native

/-! ## The typed join (e.g. `Loan ⋈ Member`: one column, by target id) -/

namespace LeanDb.Native
open LeanDb

/-- Lower the join to `Read.linkField`: the targets some edge links to
    `parent`, each once, in target-id order, selecting `column` alone (no other
    target column is read or decoded). -/
def LinkStorage.project {s P T E V} [IsSchema s] [LeanDb.Model.Entity P]
    (link : LinkStorage s P T E) (column : @FieldStorage T V link.target.entity)
    (parent : Ontology.Ref P) : Except String (Read s (List V)) :=
  letI := link.parent.entity
  letI := link.target.entity
  letI := link.edge.entity
  letI := link.edge.schema
  letI := link.target.schema
  match refToId parent with
  | .error why => .error why
  | .ok id => .ok do
      let values ← Read.linkField link.relation id column.field
      return column.valueType ▸ values

/-- Lower an authored `if h : allowed then visible <$> Book.borrowers … h else hidden`
    to `Read.discloseIf`: when `allowed` is false the read IS `pure hidden`, so no
    statement is prepared (`LinkStorage.projectIf_denied`). -/
def LinkStorage.projectIf {s P T E V β} [IsSchema s] [LeanDb.Model.Entity P]
    (link : LinkStorage s P T E) (column : @FieldStorage T V link.target.entity)
    (parent : Ontology.Ref P) (allowed : Prop) [Decidable allowed]
    (visible : List V → β) (hidden : β) : Except String (Read s β) :=
  match link.project column parent with
  | .error why => .error why
  | .ok read => .ok (Read.discloseIf allowed (fun _ => read) visible hidden)

theorem LinkStorage.projectIf_denied {s P T E V β} [IsSchema s] [LeanDb.Model.Entity P]
    (link : LinkStorage s P T E) (column : @FieldStorage T V link.target.entity)
    (parent : Ontology.Ref P) (allowed : Prop) [Decidable allowed]
    (visible : List V → β) (hidden : β) (denied : ¬ allowed) (read : Read s β)
    (lowered : link.projectIf column parent allowed visible hidden = .ok read) :
    read = .pure hidden := by
  unfold LinkStorage.projectIf at lowered
  split at lowered
  · exact absurd lowered (by simp)
  · simp only [Except.ok.injEq] at lowered
    rw [← lowered, Read.discloseIf_denied _ _ _ _ denied]

end LeanDb.Native

namespace LeanDb.Native
open LeanDb

/-- `StorageRequest.linkField` (`Query.linkField`, e.g. a book's borrowers):
    lowered to `Read.linkField` on the request's own target storage, selecting
    the one column the evidence names: each target once, in target-id order. -/
def LinkEvidence.project {s E P T V : Type} [IsSchema s] {edges : EntityStorage s E}
    {key : LeanDb.Model.LinkKey E P T} (evidence : LinkEvidence edges key)
    (targets : EntityStorage s T) {path : Ontology.FieldPath T V} (column : ColumnEvidence targets path)
    (parent : Ontology.Ref P) : Except String (Read s (List V)) :=
  letI := evidence.parentIdentity
  letI := evidence.link.parent.entity
  letI := targets.entity
  letI := evidence.link.edge.entity
  letI := evidence.link.edge.schema
  letI := targets.schema
  -- The relation names edge columns only, so it reads the request's own target
  -- storage: the column symbol and the target table come from `targets`.
  let relation := evidence.link.relation
  match refToId parent with
  | .error why => .error why
  | .ok id => .ok do
      let values ← Read.linkField relation id column.column.field
      return column.column.valueType ▸ values

end LeanDb.Native
