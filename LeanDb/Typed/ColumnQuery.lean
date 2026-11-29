import LeanDb.Typed.State

/-! Exact single-table reads shared by the SQLite and PostgreSQL interpreters.
    Column identifiers come from typed entity fields. All values are bound. -/

namespace LeanDb.ColumnQuery

inductive Comparison where
  | eq | ne | lt | le | gt | ge

inductive Condition where
  | compare (op : Comparison) (value : Col)
  | prefix (needle : String)
  | containsIgnoringCase (needle : String)

structure Filter (T : Type) [Entity T] where
  field : Entity.Field T
  condition : Condition

structure Resume where
  value : Col
  id : Int64

structure Window (T : Type) [Entity T] where
  field : Entity.Field T
  descending : Bool
  limit : Nat
  after : Option Resume

/-- An exact select on a known table, with a result type determined by its projection. -/
inductive Read (T : Type) [Entity T] : Type → Type where
  | page (window : Window T) : Read T (Array (Stored T))
  | count : Read T Nat
  | distinct (field : Entity.Field T) : Read T (Array (Entity.fieldTy field))

private def compareValues : Col → Col → Ordering
  | .int a, .int b => compare a b
  | .text a, .text b => compare a b
  | .real a, .real b => if a < b then .lt else if a == b then .eq else .gt
  | .int _, _ => .lt
  | _, .int _ => .gt
  | .text _, _ => .lt
  | _, .text _ => .gt
  | .real _, .null => .lt
  | .null, .real _ => .gt
  | .null, .null => .eq

private def Condition.matches (condition : Condition) (actual : Col) : Bool :=
  match condition, actual with
  | .compare .eq expected, actual => actual == expected
  | .compare .ne expected, actual => actual != expected
  | .compare _ .null, _ | .compare _ _, .null => false
  | .compare op expected, actual =>
    let order := compareValues actual expected
    match op with
    | .lt => order == .lt
    | .le => order.isLE
    | .gt => order == .gt
    | .ge => order.isGE
    | .eq => order == .eq
    | .ne => order != .eq
  | .prefix needle, .text actual => actual.startsWith needle
  | .containsIgnoringCase needle, .text actual => actual.toLower.contains needle.toLower
  | _, _ => false

private def encoded [Entity T] (field : Entity.Field T) (row : Stored T) : Col :=
  (Entity.codec field).toCol (Entity.get field row.val)

private def compareKeys (descending : Bool) (a b : Resume) : Ordering :=
  match a.value, b.value with
  | .null, .null => if descending then compare b.id a.id else compare a.id b.id
  | .null, _ => .gt
  | _, .null => .lt
  | _, _ =>
    let order := compareValues a.value b.value
    let order := if order == .eq then compare a.id b.id else order
    if descending then order.swap else order

def Read.denote [Entity T] (query : Read T A) (filters : List (Filter T))
    (rows : List (Stored T)) : A :=
  let matching := rows.filter fun row =>
    filters.all fun filter => filter.condition.matches (encoded filter.field row)
  match (generalizing := true) query with
  | .page window =>
    let key := fun row => Resume.mk (encoded window.field row) row.id.toInt64
    let matching := matching.filter fun row =>
      window.after.all (fun after => compareKeys window.descending (key row) after == .gt)
    (matching.mergeSort (fun a b => (compareKeys window.descending (key a) (key b)).isLE)
      |>.take window.limit).toArray
  | .count => matching.length
  | .distinct field =>
    let pairs := matching.map fun row => (encoded field row, Entity.get field row.val)
    (pairs.mergeSort (fun a b => (compareValues a.1 b.1).isLE) |>.eraseDupsBy
      (fun a b => a.1 == b.1) |>.map Prod.snd).toArray

inductive Dialect where
  | sqlite | postgres

private def Dialect.placeholder (dialect : Dialect) (offset : Nat) : String :=
  match dialect with
  | .sqlite => "?"
  | .postgres => "$" ++ toString (offset + 1)

private def Comparison.sql : Comparison → String
  | .eq => "="
  | .ne => "<>"
  | .lt => "<"
  | .le => "<="
  | .gt => ">"
  | .ge => ">="

private def Condition.render (condition : Condition) (dialect : Dialect) (column : String)
    (offset : Nat) : String × Array Col :=
  let param := dialect.placeholder offset
  match condition with
  | .compare .eq .null => (s!"{column} IS NULL", #[])
  | .compare .ne .null => (s!"{column} IS NOT NULL", #[])
  | .compare _ .null => ("1 = 0", #[])
  | .compare .ne value =>
    (s!"({column} <> {param} OR {column} IS NULL)", #[value])
  | .compare op value => (s!"{column} {op.sql} {param}", #[value])
  | .prefix needle =>
    match dialect with
    | .sqlite => (s!"instr({column}, {param}) = 1", #[.text needle])
    | .postgres => (s!"pg_catalog.strpos({column}, {param}) = 1", #[.text needle])
  | .containsIgnoringCase needle =>
    match dialect with
    | .sqlite => (s!"instr(lower({column}), {param}) > 0", #[.text needle.toLower])
    | .postgres =>
      (s!"pg_catalog.strpos(pg_catalog.lower({column} COLLATE pg_catalog.\"C\"), {param}) > 0",
        #[.text needle.toLower])

private def Window.resume [Entity T] (window : Window T) (dialect : Dialect) (after : Resume)
    (offset : Nat) : String × Array Col :=
  let column := quoteIdent (Entity.fieldName window.field)
  let first := dialect.placeholder offset
  let second := dialect.placeholder (offset + 1)
  let op := if window.descending then "<" else ">"
  match after.value with
  | .null => (s!"({column} IS NULL AND id {op} {first})", #[.int after.id])
  | value =>
    let seek := s!"({column}, id) {op} ({first}, {second})"
    let predicate := if (Entity.fieldSpec window.field).nullable then
      s!"({seek} OR {column} IS NULL)" else seek
    (predicate, #[value, .int after.id])

private def Read.renderTail [Entity T] (dialect : Dialect) (offset : Nat) :
    {A : Type} → Read T A → String × Option String × String × Array Col
  | _, .count => ("COUNT(*)", none, "", #[])
  | _, .distinct field =>
    let column := quoteIdent (Entity.fieldName field)
    (s!"DISTINCT {column}", none, s!" ORDER BY {column} ASC NULLS LAST", #[])
  | _, .page window =>
    let (seek, binds) := match window.after with
      | some after =>
        let (clause, binds) := window.resume dialect after offset
        (some clause, binds)
      | none => (none, #[])
    let direction := if window.descending then "DESC" else "ASC"
    let column := quoteIdent (Entity.fieldName window.field)
    let projection := String.intercalate ", " ("id" :: (Entity.columns T).toList.map (quoteIdent ·.name))
    let tail := s!" ORDER BY {column} {direction} NULLS LAST, id {direction} LIMIT {dialect.placeholder (offset + binds.size)}"
    (projection, seek, tail, binds.push (.int (Int64.ofNat (min window.limit Int64.maxValue.toNatClampNeg))))

/-- Render the actual statement prepared by either backend and binds in placeholder order. -/
def Read.render [Entity T] (query : Read T A) (filters : List (Filter T))
    (dialect : Dialect) : String × Array Col := Id.run do
  let table := quoteIdent (Entity.tableName T)
  let mut clauses := #[]
  let mut args := #[]
  for filter in filters do
    let (clause, binds) := filter.condition.render dialect (quoteIdent (Entity.fieldName filter.field)) args.size
    clauses := clauses.push clause
    args := args ++ binds
  let (projection, seek, tail, binds) := renderTail dialect args.size query
  if let some seek := seek then clauses := clauses.push seek
  let whereSql := if clauses.isEmpty then "" else " WHERE " ++ String.intercalate " AND " clauses.toList
  return (s!"SELECT {projection} FROM {table}{whereSql}{tail}", args ++ binds)

def Read.exec [Entity T] (query : Read T A) (filters : List (Filter T)) : Db A :=
  let (sql, args) := query.render filters .sqlite
  match query with
  | .page _ => fetchSelectedRows T sql args
  | .count =>
    untrackedSqlite fun db => do
      let stmt ← db.prepare sql
      bindCols stmt 1 args
      if ← stmt.step then return (← stmt.columnInt64 0).toNatClampNeg else return 0
  | .distinct field => do
    let name := Entity.fieldName field
    let table := Entity.tableName T
    let cols ← untrackedSqlite fun db => do
      let stmt ← db.prepare sql
      bindCols stmt 1 args
      let mut cols := #[]
      while ← stmt.step do
        cols := cols.push (← readCol stmt 0)
      return cols
    cols.mapM fun col => do
      let some col := col | throw (.decode table name "unsupported SQLite value")
      DbM.ofExcept (((Entity.codec field).fromCol col).mapError (.decode table name))

end LeanDb.ColumnQuery
