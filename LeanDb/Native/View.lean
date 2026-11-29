import LeanDb.Native.ColumnQuery
import LeanDb.Model.View
import LeanDb.Typed.Read

namespace LeanDb.Native

open LeanDb.Model (PageCursor PageResult SqlParam OrderDir maxPageLimit)
open ColumnQuery (Filter Projected Dialect Resume Projection ForeignJoin JoinedRead)

/-- A validated keyset view over a native entity. Shared by typed reads and model interpreters. -/
structure ViewPlan (T A : Type) [Entity T] where
  projection : Projection T A
  filters : List (Filter T)
  window : ColumnQuery.Window T
  limit : Nat

def ViewPlan.render [Entity T] (plan : ViewPlan T A) (dialect : Dialect) : String × Array Col :=
  (ColumnQuery.Read.project plan.window plan.projection).render plan.filters dialect

private def cursorOfKey (key : Resume) : Except String PageCursor := do
  let sortVal ← match key.value with
    | .null => pure none
    | .int value => pure (some (.integer value.toInt))
    | .text value => pure (some (.text value))
    | .real _ => throw "view order column is not an integer or text scalar"
  if let some why := sortVal.bind SqlParam.validationError then throw why
  unless key.id > 0 do throw "invalid view row ID"
  return ⟨sortVal, toString key.id.toInt⟩

private def finishWindow (limit : Nat) (rows : Array (Projected A)) : Except String (PageResult A) := do
  let page ← PageResult.ofWindow limit rows (fun row => cursorOfKey row.key)
  return page.map (·.value)

def ViewPlan.finish [Entity T] (plan : ViewPlan T A) (rows : Array (Projected A)) :
    Except String (PageResult A) :=
  finishWindow plan.limit rows

def ViewPlan.read [IsSchema s] [Entity T] [IsSchema.Has s T] (plan : ViewPlan T A) :
    Read s (Except String (PageResult A)) := do
  if plan.limit == 0 then return .ok { rows := #[], nextCursor := none }
  plan.finish <$> Read.columnQuery (.project plan.window plan.projection) plan.filters

structure JoinedViewPlan (T U B A : Type) [Entity T] [Entity U] where
  query : JoinedRead T U B A
  limit : Nat

def JoinedViewPlan.render [Entity T] [Entity U] (plan : JoinedViewPlan T U B A)
    (dialect : Dialect) : String × Array Col :=
  plan.query.render dialect

def JoinedViewPlan.finish [Entity T] [Entity U] (plan : JoinedViewPlan T U B A)
    (rows : Array (Projected A)) : Except String (PageResult A) :=
  finishWindow plan.limit rows

def JoinedViewPlan.read [IsSchema s] [Entity T] [Entity U] [IsSchema.Has s T] [IsSchema.Has s U]
    (plan : JoinedViewPlan T U B A) : Read s (Except String (PageResult A)) := do
  if plan.limit == 0 then return .ok { rows := #[], nextCursor := none }
  plan.finish <$> Read.joinedColumnQuery plan.query

namespace ModelQuery

open LeanDb.Model (ColFilter OrderSpec ViewProjection)

private def lowerProjection [IsSchema s] {storage : EntityStorage s T} [Ontology.HasTypeId T]
    (projection : ViewProjection (storageResources s) storage A) :
    @Projection T (Except String A) storage.entity :=
  letI := storage.entity
  match projection with
  | .pure a => Projection.pure (.ok a)
  | .apply f a =>
    ((lowerProjection f).map (fun f a => f <*> a)).apply (lowerProjection a)
  | .id => (Projection.id (T := T)).map idToRef
  | @ViewProjection.column _ _ _ _ _ _ witness =>
    (Projection.field witness.column.field).map (fun value => .ok (witness.column.valueType ▸ value))

def viewPlan [IsSchema s] {storage : EntityStorage s T} [Ontology.HasTypeId T]
    (projection : ViewProjection (storageResources s) storage A)
    (predicates : List (ColFilter (storageResources s) storage))
    (order : OrderSpec (storageResources s) storage) (limit : Nat) (cursor : Option PageCursor) :
    Except String (@ViewPlan T (Except String A) storage.entity) :=
  letI := storage.entity
  do return ⟨lowerProjection projection, ← filters predicates, ← page order limit cursor, min limit maxPageLimit⟩

def joinViewPlan [IsSchema s] {storage : EntityStorage s T} {targets : EntityStorage s U}
    [Ontology.HasTypeId T] [Ontology.HasTypeId U]
    {fk : Ontology.FieldPath T V} (column : ColumnEvidence storage fk)
    (join : LeanDb.Model.ViewJoin U B V C)
    (source : ViewProjection (storageResources s) storage (C → A))
    (target : ViewProjection (storageResources s) targets B)
    (predicates : List (ColFilter (storageResources s) storage))
    (order : OrderSpec (storageResources s) storage) (limit : Nat) (cursor : Option PageCursor) :
    Except String (@JoinedViewPlan T U (Except String B) (Except String A) storage.entity targets.entity) :=
  letI := storage.entity
  letI := targets.entity
  let target := lowerProjection target
  let build {nullable : Bool} (foreign : ForeignJoin T U nullable)
      (source : Projection T (ColumnQuery.JoinValue nullable (Except String B) → Except String A)) :
      Except String (JoinedViewPlan T U (Except String B) (Except String A)) := do
    return ⟨⟨foreign, source, target, ← filters predicates, ← page order limit cursor⟩, min limit maxPageLimit⟩
  match (generalizing := true) join with
  | .required => do
    let foreign ← ForeignJoin.ofColumn column.column.field column.column.valueType rfl
    let source := (lowerProjection source).map fun f value => f <*> value
    build foreign source
  | .optional => do
    let foreign ← ForeignJoin.ofOptionalColumn column.column.field column.column.valueType rfl
    let source := (lowerProjection source).map fun f value => f <*> value.mapM id
    build foreign source

def finishView (page : PageResult (Except String A)) : Except String (PageResult A) := do
  return { page with rows := ← page.rows.mapM id }

end ModelQuery

/-- Native identifiers retain the entity index in Lean and use a checked signed integer on the wire. -/
instance : Ontology.Wire (Id T) := ⟨Ontology.Codec.checked Ontology.Codec.int
  (fun value => do
    if value < Ontology.int64Min || value > Ontology.int64Max then
      Ontology.Validation.fail "decode.integer_range"
    else pure ⟨Int64.ofInt value⟩)
  (fun value => value.toInt64.toInt)⟩

instance : LeanDb.Model.FieldType (Id T) := ⟨.scalar, ⟨.number, true⟩⟩
instance : LeanDb.Model.FieldType Int64 := ⟨.scalar, ⟨.number, true⟩⟩

instance : Ontology.Wire Int64 := ⟨Ontology.Codec.checked Ontology.Codec.int
  (fun value => do
    if value < Ontology.int64Min || value > Ontology.int64Max then
      Ontology.Validation.fail "decode.integer_range"
    else pure (Int64.ofInt value))
  Int64.toInt⟩

private def checkedColumnValue (spec : ColumnSpec) (value : Col) : Except String Col := do
  let scalar ← match value with
    | .null =>
      if spec.nullable then return .null else throw "view column cannot be NULL"
    | .int value =>
      if spec.sqlType != .integer then throw "view scalar has the wrong SQL type"
      pure (SqlParam.integer value.toInt)
    | .text value =>
      if spec.sqlType != .text || spec.shape.isSome then throw "view scalar has the wrong SQL type"
      pure (.text value)
    | .real _ => throw "view scalar must be an integer or text"
  if let some why := scalar.validationError then throw why
  return value

def viewField [Entity T] (field : Entity.Field T) [Ontology.Wire (Entity.fieldTy field)] :
    Projection T (Entity.fieldTy field) :=
  .field field

def viewFilter [Entity T] (field : Entity.Field T) [Ontology.Wire (Entity.fieldTy field)]
    (value : Entity.fieldTy field) : Except String (Filter T) := do
  let some encoded := (Entity.codec field).toSql? value
    | throw "view filter value is outside the SQL column range"
  let encoded ← checkedColumnValue (Entity.fieldSpec field) encoded
  return ⟨field, .compare .eq encoded⟩

def viewWindow [Entity T] (field : Entity.Field T) [Ontology.Wire (Entity.fieldTy field)]
    (dir : OrderDir) (limit : Nat) (cursor : Option PageCursor) : Except String (ColumnQuery.Window T) := do
  let spec := Entity.fieldSpec field
  unless spec.sqlType == .integer || (spec.sqlType == .text && spec.shape.isNone) do
    throw "view order column must be an integer or text scalar"
  let after ← cursor.mapM fun cursor => do
    let some id := cursor.lastId.toNat?
      | throw "invalid query cursor ID"
    if id == 0 || id > Ontology.int64Max.toNat || toString id != cursor.lastId then
      throw "invalid query cursor ID"
    if let some why := cursor.sortVal.bind SqlParam.validationError then throw why
    let encoded ← checkedColumnValue spec (ModelQuery.toCol cursor.sortVal)
    return Resume.mk encoded (Int64.ofNat id)
  return ⟨field, dir == .desc, limit + 1, after⟩

end LeanDb.Native

namespace LeanDb.Model.View

scoped instance (priority := low) : Repr (LeanDb.Id T) :=
  ⟨fun value _ => repr value.toInt64⟩

end LeanDb.Model.View
