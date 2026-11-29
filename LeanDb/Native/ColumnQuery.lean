import LeanDb.Model.Filter
import LeanDb.Native.Resources
import LeanDb.Typed.ColumnQuery

/-! Typed lowering shared by the two SQL interpreters. Field names come from the
    native schema evidence, and every parameter comes from its portable scalar codec. -/

namespace LeanDb.Native.ModelQuery

open LeanDb.Model (CmpOp ColFilter OrderSpec PageCursor QueryColumn SqlParam SqlScalarKind
  ScalarPredicate maxPageLimit)

private def toCol : Option SqlParam → Col
  | none => .null
  | some (.integer value) => .int (Int64.ofInt value)
  | some (.text value) => .text value

private def comparison : CmpOp → ColumnQuery.Comparison
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le
  | .gt => .gt
  | .ge => .ge

private def condition : ScalarPredicate → ColumnQuery.Condition
  | .compare op value => .compare (comparison op) (toCol value)
  | .likePrefix needle => .prefix needle
  | .ilikeContains needle => .containsIgnoringCase needle

def checkColumn {s T V : Type} [IsSchema s] {storage : EntityStorage s T}
    (column : QueryColumn (storageResources s) storage V) :
    Except String Unit :=
  letI := storage.entity
  let field := column.witness.column.field
  let spec := Entity.fieldSpec field
  let sqlType := match column.scalar.kind with
    | .integer => SqlType.integer
    | .text => SqlType.text
  if spec.sqlType != sqlType || spec.nullable != column.scalar.nullable ||
      (sqlType == .text && spec.shape.isSome) then
    .error s!"portable query scalar does not match the SQL column {spec.name}"
  else .ok ()

def filters {s T : Type} [IsSchema s] {storage : EntityStorage s T}
    (filters : List (ColFilter (storageResources s) storage)) :
    Except String (List (@ColumnQuery.Filter T storage.entity)) :=
  letI := storage.entity
  filters.mapM fun filter => do
    checkColumn filter.column
    let predicate ← filter.op.encode filter.column
    return ⟨filter.column.witness.column.field, condition predicate⟩

def page {s T : Type} [IsSchema s] {storage : EntityStorage s T}
    (order : OrderSpec (storageResources s) storage) (limit : Nat) (cursor : Option PageCursor) :
    Except String (@ColumnQuery.Window T storage.entity) :=
  letI := storage.entity
  do
    checkColumn order.column
    let field := order.column.witness.column.field
    let after : Option ColumnQuery.Resume ← cursor.mapM fun cursor => do
      let id ← cursor.validate order.column
      return ⟨toCol cursor.sortVal, Int64.ofNat id⟩
    return { field, descending := order.dir == .desc, limit := min limit maxPageLimit + 1, after }

def cursor {s T : Type} [IsSchema s] {storage : EntityStorage s T}
    (order : OrderSpec (storageResources s) storage) (value : T) (id : String) :
    Except String PageCursor := do
  let sortVal ← order.column.encode (order.column.path.get value)
  return { sortVal, lastId := id }

end LeanDb.Native.ModelQuery
