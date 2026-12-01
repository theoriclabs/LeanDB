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

def cursorOfKey (key : Resume) : Except String PageCursor := do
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

/-- Model join legs lowered to SQL legs. `Row` is the curried type the lowered base
    projection must yield; `adapt` turns the base projection's checked row constructor into it,
    threading each leg's checked target value. -/
structure LoweredJoins (s T R A : Type) [IsSchema s] [Entity T] where
  {Row : Type}
  legs : ColumnQuery.JoinLegs s T Row (Except String A)
  adapt : Except String R → Row

/-- Lower each join leg with the existing per-entity projection lowering, checking that the
    key column is a required (INNER JOIN) or nullable (LEFT JOIN) foreign key to the target. -/
def lowerJoins [IsSchema s] {storage : EntityStorage s T} [Ontology.HasTypeId T] :
    LeanDb.Model.ViewJoins (storageResources s) storage R A →
      Except String (@LoweredJoins s T R A _ storage.entity)
  | .done => letI := storage.entity; .ok ⟨.done, id⟩
  | @LeanDb.Model.ViewJoins.join _ _ _ U _ _ _ _ _ instU targets _ column kind target rest =>
    letI := storage.entity
    letI := targets.entity
    letI := targets.schema
    letI : LeanDb.Model.Entity U := instU
    match lowerJoins rest with
    | .error why => .error why
    | .ok lowered =>
      let target := lowerProjection target
      match (generalizing := true) kind with
      | .required =>
        match ForeignJoin.ofColumn column.column.field column.column.valueType rfl with
        | .error why => .error why
        | .ok foreign =>
          .ok ⟨.leg foreign target lowered.legs, fun build value => lowered.adapt (build <*> value)⟩
      | .optional =>
        match ForeignJoin.ofOptionalColumn column.column.field column.column.valueType rfl with
        | .error why => .error why
        | .ok foreign =>
          .ok ⟨.leg foreign target lowered.legs, fun build value => lowered.adapt (build <*> value.mapM id)⟩

/-- The one SQL read of a model view request: base projection, join legs, base filters, and
    the window (or single-row) selection. -/
def viewRead [IsSchema s] {storage : EntityStorage s T} [Ontology.HasTypeId T]
    (projection : ViewProjection (storageResources s) storage R)
    (joins : LeanDb.Model.ViewJoins (storageResources s) storage R A)
    (predicates : List (ColFilter (storageResources s) storage))
    (seek : @ColumnQuery.Seek T storage.entity) :
    Except String (@ColumnQuery.ViewRead s _ T (Except String A) storage.entity) :=
  letI := storage.entity
  match lowerJoins joins, filters predicates with
  | .error why, _ | _, .error why => .error why
  | .ok lowered, .ok filters =>
    .ok { source := (lowerProjection projection).map lowered.adapt, legs := lowered.legs, filters, seek }

/-- A keyset page of checked rows: the lookahead row decides the cursor. -/
def finishPage (limit : Nat) (rows : Array (Projected (Except String A))) :
    Except String (PageResult A) := do
  let page ← PageResult.ofWindow limit rows (fun row => cursorOfKey row.key)
  return { page with rows := ← page.rows.mapM (·.value) }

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
