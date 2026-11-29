import LeanDb.Typed.State

/-! Exact column reads shared by the SQLite and PostgreSQL interpreters.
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

structure SelectedColumn where
  name : String
  sqlType : SqlType

private def idColumn : SelectedColumn := ⟨"id", .integer⟩

private def selectedField [Entity T] (field : Entity.Field T) : SelectedColumn :=
  let spec := Entity.fieldSpec field
  ⟨spec.name, spec.sqlType⟩

/-- Build an exact projection from the ID and typed SQL fields. The constructor is
    private so a caller cannot supply an unrelated denotation or decoder. -/
structure Projection (T A : Type) [Entity T] where
  private mk ::
  private columns : List SelectedColumn
  private get : Stored T → A
  private decode : (String → Except DbError Col) → Except DbError A

def Projection.pure [Entity T] (value : A) : Projection T A :=
  ⟨[], fun _ => value, fun _ => .ok value⟩

def Projection.apply [Entity T] (function : Projection T (A → B)) (value : Projection T A) :
    Projection T B :=
  ⟨function.columns ++ value.columns,
    (fun row => function.get row (value.get row)),
    (fun read => do return (← function.decode read) (← value.decode read))⟩

def Projection.map [Entity T] (f : A → B) (projection : Projection T A) : Projection T B :=
  (Projection.pure f).apply projection

def Projection.id [Entity T] : Projection T (Id T) :=
  ⟨[idColumn], (·.id), fun read => do
    let .int rowId ← read "id" | throw (.decode (Entity.tableName T) "id" "expected integer")
    return ⟨rowId⟩⟩

def Projection.field [Entity T] (field : Entity.Field T) : Projection T (Entity.fieldTy field) :=
  let column := selectedField field
  ⟨[column], fun row => Entity.get field row.val, fun read => do
    ((Entity.codec field).fromCol (← read column.name)).mapError (.decode (Entity.tableName T) column.name)⟩

/-- Preserve declaration order, including each physical column at most once. -/
def Projection.windowColumns [Entity T] (projection : Projection T A) (window : Window T) :
    Array SelectedColumn :=
  (projection.columns ++ [selectedField window.field, idColumn]).eraseDupsBy
    (fun a b => a.name == b.name) |>.toArray

structure Projected (A : Type) where
  value : A
  key : Resume

private def decodeSelected (T : Type) [Entity T]
    (columns : Array SelectedColumn) (cols : Array Col) (name : String) : Except DbError Col := do
  let some value := columns.findIdx? (·.name == name) >>= (fun i => cols[i]?)
    | throw (.decode (Entity.tableName T) name "missing projected column")
  return value

def Projection.decodeWindow [Entity T] (projection : Projection T A) (window : Window T)
    (columns : Array SelectedColumn) (cols : Array Col) : Except DbError (Projected A) := do
  let read := decodeSelected T columns cols
  let .int rowId ← read "id" | throw (.decode (Entity.tableName T) "id" "expected integer")
  let order ← read (Entity.fieldName window.field)
  return ⟨← projection.decode read, ⟨order, rowId⟩⟩

/-- An exact select on a known table, with a result type determined by its projection. -/
inductive Read (T : Type) [Entity T] : Type → Type 1 where
  | page (window : Window T) : Read T (Array (Stored T))
  | project (window : Window T) (projection : Projection T A) : Read T (Array (Projected A))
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

private def Window.key [Entity T] (window : Window T) (row : Stored T) : Resume :=
  ⟨encoded window.field row, row.id.toInt64⟩

private def Window.denote [Entity T] (window : Window T) (source : A → Stored T)
    (rows : List A) : Array A :=
  let key := fun row => window.key (source row)
  let afterCursor := rows.filter fun row =>
    window.after.all (fun after => compareKeys window.descending (key row) after == .gt)
  (afterCursor.mergeSort (fun a b => (compareKeys window.descending (key a) (key b)).isLE)
    |>.take window.limit).toArray

private def matchesFilters [Entity T] (filters : List (Filter T)) (row : Stored T) : Bool :=
  filters.all fun filter => filter.condition.matches (encoded filter.field row)

def Read.denote [Entity T] (query : Read T A) (filters : List (Filter T))
    (rows : List (Stored T)) : A :=
  let matching := rows.filter (matchesFilters filters)
  match (generalizing := true) query with
  | .page window => window.denote id matching
  | .project window projection =>
    (window.denote id matching).map fun row => ⟨projection.get row, window.key row⟩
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
    (offset : Nat) (qualifier : String) : String × Array Col :=
  let column := qualifier ++ quoteIdent (Entity.fieldName window.field)
  let rowId := qualifier ++ "id"
  let first := dialect.placeholder offset
  let second := dialect.placeholder (offset + 1)
  let op := if window.descending then "<" else ">"
  match after.value with
  | .null => (s!"({column} IS NULL AND {rowId} {op} {first})", #[.int after.id])
  | value =>
    let seek := s!"({column}, {rowId}) {op} ({first}, {second})"
    let predicate := if (Entity.fieldSpec window.field).nullable then
      s!"({seek} OR {column} IS NULL)" else seek
    (predicate, #[value, .int after.id])

private def Window.renderTail [Entity T] (window : Window T) (dialect : Dialect) (offset : Nat)
    (projection : String) (qualifier : String := "") : String × Option String × String × Array Col :=
  let (seek, binds) := match window.after with
    | some after =>
      let (clause, binds) := window.resume dialect after offset qualifier
      (some clause, binds)
    | none => (none, #[])
  let direction := if window.descending then "DESC" else "ASC"
  let column := qualifier ++ quoteIdent (Entity.fieldName window.field)
  let tail := s!" ORDER BY {column} {direction} NULLS LAST, {qualifier}id {direction} LIMIT {dialect.placeholder (offset + binds.size)}"
  (projection, seek, tail, binds.push (.int (Int64.ofNat (min window.limit Int64.maxValue.toNatClampNeg))))

private def Read.renderTail [Entity T] (dialect : Dialect) (offset : Nat) :
    {A : Type} → Read T A → String × Option String × String × Array Col
  | _, .count => ("COUNT(*)", none, "", #[])
  | _, .distinct field =>
    let column := quoteIdent (Entity.fieldName field)
    (s!"DISTINCT {column}", none, s!" ORDER BY {column} ASC NULLS LAST", #[])
  | _, .page window =>
    let projection := String.intercalate ", " ("id" :: (Entity.columns T).toList.map (quoteIdent ·.name))
    window.renderTail dialect offset projection
  | _, .project window projection =>
    let columns := projection.windowColumns window
    window.renderTail dialect offset (String.intercalate ", " (columns.toList.map (quoteIdent ·.name)))

private def renderSelect [Entity T] (dialect : Dialect) (filters : List (Filter T))
    (fromSql qualifier : String) (tailOf : Nat → String × Option String × String × Array Col) :
    String × Array Col := Id.run do
  let mut clauses := #[]
  let mut args := #[]
  for filter in filters do
    let column := qualifier ++ quoteIdent (Entity.fieldName filter.field)
    let (clause, binds) := filter.condition.render dialect column args.size
    clauses := clauses.push clause
    args := args ++ binds
  let (projection, seek, tail, binds) := tailOf args.size
  if let some seek := seek then clauses := clauses.push seek
  let whereSql := if clauses.isEmpty then "" else " WHERE " ++ String.intercalate " AND " clauses.toList
  return (s!"SELECT {projection} FROM {fromSql}{whereSql}{tail}", args ++ binds)

/-- Render the actual statement prepared by either backend and binds in placeholder order. -/
def Read.render [Entity T] (query : Read T A) (filters : List (Filter T))
    (dialect : Dialect) : String × Array Col :=
  renderSelect dialect filters (quoteIdent (Entity.tableName T)) ""
    (fun offset => renderTail dialect offset query)

private def fetchProjection (sql : String) (args : Array Col) (columns : Array SelectedColumn)
    (table : String) (decode : Array Col → Except DbError A) : Db (Array A) := do
  let rows ← untrackedSqlite fun db => do
    let stmt ← db.prepare sql
    bindCols stmt 1 args
    let mut rows := #[]
    while ← stmt.step do
      let mut cols := #[]
      for i in [:columns.size] do
        cols := cols.push (← readCol stmt (Int32.ofNat i))
      rows := rows.push cols
    return rows
  DbM.ofExcept <| rows.mapM fun row => do
    let cols ← (row.zip columns).mapM fun (value, column) =>
      match value with
      | some col => .ok col
      | none => .error (.decode table column.name "unsupported SQLite value")
    decode cols

def Read.exec [Entity T] (query : Read T A) (filters : List (Filter T)) : Db A :=
  let (sql, args) := query.render filters .sqlite
  match query with
  | .page _ => fetchSelectedRows T sql args
  | .project window projection =>
    let columns := projection.windowColumns window
    fetchProjection sql args columns (Entity.tableName T) (projection.decodeWindow window columns)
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

/-- A to-one foreign key tied to a nominal target and checked against the SQL column spec. -/
structure ForeignJoin (T U : Type) [Entity T] [Entity U] (nullable : Bool := false) where
  private mk ::
  field : Entity.Field T
  private targetId : T → Option (Id U)

private def ForeignJoin.checked [Entity T] [Entity U] (nullable : Bool) (field : Entity.Field T)
    (targetId : T → Option (Id U)) : Except String (ForeignJoin T U nullable) := do
  let spec := Entity.fieldSpec field
  unless spec.fkTable == some (Entity.tableName U) && spec.sqlType == .integer && spec.nullable == nullable do
    let kind := if nullable then "nullable" else "required"
    throw s!"{Entity.tableName T}.{spec.name} is not a {kind} foreign key to {Entity.tableName U}"
  return ⟨field, targetId⟩

def ForeignJoin.ofKey [Entity T] [Entity U] [HasForeignKey T] (key : ForeignKey T)
    (targetType : ForeignKey.Target key = U) (nullable : Bool := false) :
    Except String (ForeignJoin T U nullable) :=
  checked nullable (ForeignKey.field key) fun row => targetType ▸ ForeignKey.get key row

def ForeignJoin.ofColumn [Entity T] [Entity U] {V : Type} [ReferenceValue V]
    (field : Entity.Field T) (valueType : Entity.fieldTy field = V)
    (targetType : ReferenceValue.Target (α := V) = U) : Except String (ForeignJoin T U) :=
  checked false field fun row => some (targetType ▸ ReferenceValue.id (valueType ▸ Entity.get field row))

def ForeignJoin.ofOptionalColumn [Entity T] [Entity U] {V : Type} [ReferenceValue V]
    (field : Entity.Field T) (valueType : Entity.fieldTy field = Option V)
    (targetType : ReferenceValue.Target (α := V) = U) : Except String (ForeignJoin T U true) :=
  checked true field fun row =>
    targetType ▸ (valueType ▸ Entity.get field row : Option V).map ReferenceValue.id

/-- The FK nullability determines the type delivered to the base projection. -/
abbrev JoinValue (nullable : Bool) (B : Type) : Type :=
  match nullable with
  | false => B
  | true => Option B

private def JoinValue.ofMatch (nullable : Bool) (value : Option B) : Option (JoinValue nullable B) :=
  match nullable with
  | false => value
  | true => some value

private def Projection.joinColumns [Entity U] (projection : Projection U B)
    (nullable : Bool) : Array SelectedColumn :=
  let columns := if nullable then projection.columns ++ [idColumn] else projection.columns
  (columns.eraseDupsBy (fun a b => a.name == b.name)).toArray

private def Projection.decodeJoin [Entity U] (projection : Projection U B) (nullable : Bool)
    (read : String → Except DbError Col) : Except DbError (JoinValue nullable B) :=
  match nullable with
  | false => projection.decode read
  | true => do
    match ← read "id" with
    | .null => return none
    | .int _ => return some (← projection.decode read)
    | _ => throw (.decode (Entity.tableName U) "id" "expected integer or NULL")

/-- Only the base row is filtered and paged. The target's primary key
    makes the join cardinality at most one row per base row. -/
structure JoinedRead (T U B A : Type) [Entity T] [Entity U] where
  {nullable : Bool}
  foreign : ForeignJoin T U nullable
  source : Projection T (JoinValue nullable B → A)
  target : Projection U B
  filters : List (Filter T)
  window : Window T

def JoinedRead.denote [Entity T] [Entity U] (query : JoinedRead T U B A)
    (source : List (Stored T)) (targets : List (Stored U)) : Array (Projected A) :=
  let targets := targets.foldl (fun (map : Std.HashMap Int64 (Stored U)) row =>
    map.insert row.id.toInt64 row) {}
  let matching := (source.filter (matchesFilters query.filters)).filterMap fun row =>
    let matched := (query.foreign.targetId row.val).bind fun id => targets[id.toInt64]?
    if query.nullable || matched.isSome then some (row, matched) else none
  (query.window.denote Prod.fst matching).filterMap fun (row, target) =>
    (JoinValue.ofMatch query.nullable (target.map query.target.get)).map fun value =>
      ⟨query.source.get row value, query.window.key row⟩

def JoinedRead.columns [Entity T] [Entity U] (query : JoinedRead T U B A) : Array SelectedColumn :=
  query.source.windowColumns query.window ++ (query.target.joinColumns query.nullable)

def JoinedRead.render [Entity T] [Entity U] (query : JoinedRead T U B A) (dialect : Dialect) :
    String × Array Col :=
  let base := quoteIdent (Entity.tableName T)
  let target := quoteIdent (Entity.tableName U)
  let fk := quoteIdent (Entity.fieldName query.foreign.field)
  let join := if query.nullable then "LEFT JOIN" else "INNER JOIN"
  let fromSql := s!"{base} AS base {join} {target} AS target ON base.{fk} = target.id"
  let sourceCols := (query.source.windowColumns query.window).toList.map (("base." ++ ·) ∘ quoteIdent ∘ (·.name))
  let targetCols := (query.target.joinColumns query.nullable).toList.map (("target." ++ ·) ∘ quoteIdent ∘ (·.name))
  let selected := String.intercalate ", " (sourceCols ++ targetCols)
  renderSelect dialect query.filters fromSql "base."
    (fun offset => query.window.renderTail dialect offset selected "base.")

def JoinedRead.decode [Entity T] [Entity U] (query : JoinedRead T U B A) (cols : Array Col) :
    Except DbError (Projected A) := do
  let sourceCols := query.source.windowColumns query.window
  let fromSource := cols.extract 0 sourceCols.size
  let fromTarget := cols.extract sourceCols.size cols.size
  let source ← query.source.decodeWindow query.window sourceCols fromSource
  let target ← query.target.decodeJoin query.nullable (decodeSelected U (query.target.joinColumns query.nullable) fromTarget)
  return ⟨source.value target, source.key⟩

def JoinedRead.exec [Entity T] [Entity U] (query : JoinedRead T U B A) : Db (Array (Projected A)) :=
  let (sql, args) := query.render .sqlite
  fetchProjection sql args query.columns (Entity.tableName T) query.decode

end LeanDb.ColumnQuery
