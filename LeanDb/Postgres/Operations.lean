import LeanDb.Native.Operations
import LeanDb.Postgres.Conn
import LeanDb.Postgres.Schema

namespace LeanDb.Postgres

open LeanDb (quoteIdent)
open LeanDb.Native (EntityStorage UniqueStorage LinkEvidence ColumnEvidence StorageFault refToId idToRef)

/-- Storage faults abort the model program. Driver faults also abort, but are reported
    separately by the transaction runner. -/
abbrev StorageM := ExceptT StorageFault PgM

private def params (cols : Array LeanDb.Col) : Array PgParam :=
  cols.map ToPgParam.toPgParam

private def bound (i : Nat) : String := "$" ++ toString (i + 1)

private def csv (xs : Array String) : String := String.intercalate ", " xs.toList

private def projection (T : Type) [LeanDb.Entity T] : String :=
  csv (#["id"] ++ (LeanDb.Entity.columns T).map (quoteIdent ·.name))

private def decodeError : LeanDb.DbError → PgError
  | .decode table column why => .decode (table ++ "." ++ column) why
  | err => .decode "" err.message

private def decodeCols (row : PgRow) (offset : Nat) (columns : Array LeanDb.ColumnSpec) :
    Except PgError (Array LeanDb.Col) :=
  let sliced := { row with
    fields := row.fields.extract offset row.fields.size
    values := row.values.extract offset row.values.size }
  sliced.toColsFor (columns.map (·.sqlType))

private def decodeEntity {T : Type} [LeanDb.Entity T] (row : PgRow) :
    PgM (LeanDb.Id T × T) := do
  let id : Int64 ← row.getAs 0
  let cols ← decodeCols row 1 (LeanDb.Entity.columns T)
  let mut value ← (LeanDb.Entity.decode cols).mapError decodeError
  for child in LeanDb.Entity.children (α := T) do
    let cols := child.recordColumns
    let fields := csv (#["position"] ++ cols.map (quoteIdent ·.name))
    let rows ← query s!"SELECT {fields} FROM {quoteIdent child.table} WHERE parent = $1 ORDER BY position"
      #[.int64 id]
    let items ← rows.mapM fun row => do
      let position ← row.getAs (α := Nat) 0
      return (position, ← decodeCols row 1 cols)
    value ← (child.attach items value).mapError decodeError
  match LeanDb.Entity.check T value with
  | .ok _ => return (⟨id⟩, value)
  | .error failure => throw (.decode (LeanDb.Entity.tableName T) (String.intercalate ", " failure.names))

private def decodeModelRow {T Scope : Type} [LeanDb.Model.Entity T] [LeanDb.Entity T]
    (row : PgRow) : StorageM (LeanDb.Model.Row Scope T) := do
  let (id, value) ← liftM (decodeEntity (T := T) row)
  let ref ← (idToRef id).mapError StorageFault.invalidIdentity
  return LeanDb.Model.Trusted.row ref value

private def selectModelRows {T Scope : Type} [LeanDb.Model.Entity T] [LeanDb.Entity T]
    (suffix : String) (arguments : Array PgParam := #[]) :
    StorageM (Array (LeanDb.Model.Row Scope T)) := do
  let rows ← liftM (query s!"SELECT {projection T} FROM {quoteIdent (LeanDb.Entity.tableName T)}{suffix}" arguments)
  rows.mapM decodeModelRow

private def selectModelOne {T Scope : Type} [LeanDb.Model.Entity T] [LeanDb.Entity T]
    (suffix : String) (arguments : Array PgParam := #[]) :
    StorageM (Option (LeanDb.Model.Row Scope T)) := do
  return (← selectModelRows (T := T) (Scope := Scope) suffix arguments)[0]?

-- A known NULL uses IS NULL; non-null keys use indexable equality.
private def keyCondition (names : Array String) (values : Array LeanDb.Col) : String × Array PgParam := Id.run do
  let mut clauses := #[]
  let mut args := #[]
  for (name, value) in names.toList.zip values.toList do
    let column := quoteIdent name
    match value with
    | .null => clauses := clauses.push s!"{column} IS NULL"
    | _ =>
      clauses := clauses.push s!"{column} = {bound args.size}"
      args := args.push (ToPgParam.toPgParam value)
  return (String.intercalate " AND " clauses.toList, args)

def EntityStorage.find {s T Scope} [LeanDb.IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) (reference : Ontology.Ref T) :
    StorageM (Option (LeanDb.Model.Row Scope T)) :=
  letI := storage.entity
  do
    let id ← (refToId reference).mapError StorageFault.invalidReference
    selectModelOne " WHERE id = $1" #[.int64 id.toInt64]

def EntityStorage.findBy {s T K Scope} [LeanDb.IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) {key : LeanDb.Model.UniqueKey T K}
    (lookup : UniqueStorage storage key) (value : K) :
    StorageM (Option (LeanDb.Model.Row Scope T)) :=
  letI := storage.entity
  letI := storage.unique
  do
    let (whereSql, args) := keyCondition (LeanDb.Unique.columns lookup.index)
      (LeanDb.Unique.encodeKey lookup.index (lookup.encode value))
    selectModelOne s!" WHERE {whereSql} ORDER BY id LIMIT 1" args

def EntityStorage.select {s T Scope} [LeanDb.IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) : StorageM (List (LeanDb.Model.Row Scope T)) :=
  letI := storage.entity
  do
    return (← selectModelRows (T := T) (Scope := Scope) " ORDER BY id").toList

open LeanDb.Model (ColFilter OrderSpec PageCursor PageResult QueryColumn Row maxPageLimit)
open LeanDb.Native (storageResources)

def EntityStorage.queryPage {s T Scope : Type} [LeanDb.IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) (filters : List (ColFilter (storageResources s) storage))
    (order : OrderSpec (storageResources s) storage) (limit : Nat) (cursor : Option PageCursor) :
    StorageM (PageResult (Row Scope T)) :=
  letI := storage.entity
  do
    let filters ← (LeanDb.Native.ModelQuery.filters filters).mapError StorageFault.invalidQuery
    let window ← (LeanDb.Native.ModelQuery.page order limit cursor).mapError StorageFault.invalidQuery
    let limit := min limit maxPageLimit
    if limit == 0 then return { rows := #[], nextCursor := none }
    let (sql, args) := (LeanDb.ColumnQuery.Read.page window).render filters .postgres
    let rows ← liftM (query sql (params args))
    let rows ← rows.mapM decodeModelRow
    (PageResult.ofWindow limit rows (fun row => LeanDb.Native.ModelQuery.cursor order row.value row.id.key))
      |>.mapError StorageFault.invalidQuery

private def queryProjection (statement : String × Array LeanDb.Col)
    (columns : Array LeanDb.ColumnQuery.SelectedColumn) (decode : Array LeanDb.Col → Except LeanDb.DbError A) :
    PgM (Array A) := do
  let types := columns.map (·.sqlType)
  let rows ← query statement.1 (params statement.2)
  rows.mapM fun row => do
    let cols ← row.toColsFor types
    (decode cols).mapError decodeError

/-- Execute a validated native view plan on the current connection. One SELECT supplies
    both the projected rows and the keyset cursor. -/
def viewPage {T A : Type} [LeanDb.Entity T] (plan : LeanDb.Native.ViewPlan T A) :
    PgM (Except String (PageResult A)) := do
  if plan.limit == 0 then return .ok { rows := #[], nextCursor := none }
  let columns := plan.projection.windowColumns plan.window
  return plan.finish (← queryProjection (plan.render .postgres) columns
    (plan.projection.decodeWindow plan.window columns))

/-- Execute a validated FK join projection in a single PostgreSQL statement. -/
def joinViewPage [LeanDb.Entity T] [LeanDb.Entity U] (plan : LeanDb.Native.JoinedViewPlan T U B A) :
    PgM (Except String (PageResult A)) := do
  if plan.limit == 0 then return .ok { rows := #[], nextCursor := none }
  return plan.finish (← queryProjection (plan.render .postgres) plan.query.columns plan.query.decode)

/-- Execute a model view read (base projection and join legs) in one PostgreSQL statement. -/
def viewRead {s T A : Type} [LeanDb.IsSchema s] [LeanDb.Entity T]
    (query : LeanDb.ColumnQuery.ViewRead s T A) : PgM (Array (LeanDb.ColumnQuery.Projected A)) :=
  queryProjection (query.render .postgres) query.columns query.decode

def EntityStorage.viewPage {s T R A : Type} [LeanDb.IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T)
    (projection : LeanDb.Model.ViewProjection (storageResources s) storage R)
    (joins : LeanDb.Model.ViewJoins (storageResources s) storage R A)
    (filters : List (ColFilter (storageResources s) storage))
    (order : OrderSpec (storageResources s) storage) (limit : Nat) (cursor : Option PageCursor) :
    StorageM (PageResult A) :=
  letI := storage.entity
  match LeanDb.Native.ModelQuery.page order limit cursor with
  | .error why => throw (StorageFault.invalidQuery why)
  | .ok window =>
    match LeanDb.Native.ModelQuery.viewRead projection joins filters (.window window) with
    | .error why => throw (StorageFault.invalidQuery why)
    | .ok query => do
      let limit := min limit maxPageLimit
      if limit == 0 then return { rows := #[], nextCursor := none }
      let rows ← liftM (viewRead query)
      (LeanDb.Native.ModelQuery.finishPage limit rows).mapError StorageFault.invalidQuery

def EntityStorage.viewOne {s T R A : Type} [LeanDb.IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T)
    (projection : LeanDb.Model.ViewProjection (storageResources s) storage R)
    (joins : LeanDb.Model.ViewJoins (storageResources s) storage R A)
    (id : Option (Ontology.Ref T)) (filters : List (ColFilter (storageResources s) storage)) :
    StorageM (Option A) :=
  letI := storage.entity
  match id.mapM refToId with
  | .error why => throw (StorageFault.invalidReference why)
  | .ok rowId =>
    match LeanDb.Native.ModelQuery.viewRead projection joins filters (.first (rowId.map (·.toInt64))) with
    | .error why => throw (StorageFault.invalidQuery why)
    | .ok query => do
      let rows : Array (LeanDb.ColumnQuery.Projected (Except String A)) ← liftM (viewRead query)
      (rows[0]?.mapM LeanDb.ColumnQuery.Projected.value).mapError StorageFault.invalidQuery

def EntityStorage.queryCount {s T : Type} [LeanDb.IsSchema s] (storage : EntityStorage s T)
    (filters : List (ColFilter (storageResources s) storage)) : StorageM Nat :=
  letI := storage.entity
  do
    let filters ← (LeanDb.Native.ModelQuery.filters filters).mapError StorageFault.invalidQuery
    let (sql, args) := (LeanDb.ColumnQuery.Read.count (T := T)).render filters .postgres
    let row ← liftM (queryOne? sql (params args))
    if let some row := row then
      liftM (m := PgM) (row.getAs (α := Nat) 0)
    else
      liftM (m := PgM) (throw (.protocol "queryCount returned no row"))

def EntityStorage.queryDistinct {s T V : Type} [LeanDb.IsSchema s] (storage : EntityStorage s T)
    (column : QueryColumn (storageResources s) storage V)
    (filters : List (ColFilter (storageResources s) storage)) : StorageM (Array V) :=
  letI := storage.entity
  do
    let filters ← (LeanDb.Native.ModelQuery.filters filters).mapError StorageFault.invalidQuery
    (LeanDb.Native.ModelQuery.checkColumn column).mapError StorageFault.invalidQuery
    let field := column.witness.column.field
    let spec := LeanDb.Entity.fieldSpec field
    let (sql, args) := (LeanDb.ColumnQuery.Read.distinct field).render filters .postgres
    let rows ← liftM (query sql (params args))
    let values ← liftM (m := PgM) (rows.mapM fun row => do
      let cols ← row.toColsFor #[spec.sqlType]
      (@LeanDb.fromCol _ (LeanDb.Entity.codec field) cols[0]!).mapError (PgError.decode spec.name))
    return column.witness.column.valueType ▸ values

def LinkEvidence.project {s E P T V : Type} [LeanDb.IsSchema s] {edges : EntityStorage s E}
    {key : LeanDb.Model.LinkKey E P T} (evidence : LinkEvidence edges key)
    (targets : EntityStorage s T) {path : Ontology.FieldPath T V} (column : ColumnEvidence targets path)
    (parent : Ontology.Ref P) : StorageM (List V) :=
  letI := evidence.parentIdentity
  letI := targets.entity
  letI := evidence.link.edge.entity
  do
    let id ← (refToId parent).mapError StorageFault.invalidReference
    let relation := evidence.link.relation
    let edge := quoteIdent (LeanDb.Entity.tableName E)
    let parentColumn := quoteIdent (LeanDb.Entity.fieldName relation.parentField)
    let targetColumn := quoteIdent (LeanDb.Entity.fieldName relation.targetField)
    let field := column.column.field
    let spec := LeanDb.Entity.fieldSpec field
    let sql := s!"SELECT target.{quoteIdent spec.name} FROM {quoteIdent (LeanDb.Entity.tableName T)} AS target " ++
      s!"WHERE EXISTS (SELECT 1 FROM {edge} AS edge WHERE edge.{parentColumn} = $1 " ++
      s!"AND edge.{targetColumn} = target.id) ORDER BY target.id"
    let rows ← liftM (query sql #[.int64 id.toInt64])
    let values ← liftM (m := PgM) (rows.mapM fun row => do
      let cols ← row.toColsFor #[spec.sqlType]
      let value ← (@LeanDb.fromCol _ (LeanDb.Entity.codec field) cols[0]!).mapError (PgError.decode spec.name)
      return value)
    return column.column.valueType ▸ values.toList

def EntityStorage.lockRows {s T Scope} [LeanDb.IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) (ids : List (Ontology.Ref T)) :
    StorageM (List (LeanDb.Model.Row Scope T)) :=
  letI := storage.entity
  do
    let ids ← ids.mapM fun ref => (refToId ref).mapError StorageFault.invalidReference
    if ids.isEmpty then return []
    let array := "{" ++ String.intercalate "," (ids.map (toString ·.toInt64)) ++ "}"
    return (← selectModelRows (T := T) (Scope := Scope)
      " WHERE id = ANY($1::bigint[]) ORDER BY id FOR UPDATE" #[.text array]).toList

def EntityStorage.claimNext {s T Scope} [LeanDb.IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) : StorageM (Option (LeanDb.Model.Row Scope T)) :=
  letI := storage.entity
  do
    selectModelOne " ORDER BY id LIMIT 1 FOR UPDATE SKIP LOCKED"

def EntityStorage.claimNextWhere {s T V Scope} [LeanDb.IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) {path : Ontology.FieldPath T V}
    (column : ColumnEvidence storage path) (expected : V) :
    StorageM (Option (LeanDb.Model.Row Scope T)) :=
  letI := storage.entity
  do
    let field := column.column.field
    let value : LeanDb.Entity.fieldTy field := column.column.valueType.symm ▸ expected
    let some encoded := (LeanDb.Entity.codec field).toSql? value | return none
    let (whereSql, args) := keyCondition #[LeanDb.Entity.fieldName field] #[encoded]
    selectModelOne s!" WHERE {whereSql} ORDER BY id LIMIT 1 FOR UPDATE SKIP LOCKED" args

private def duplicateOf {T : Type} [LeanDb.Entity T] [LeanDb.HasUnique T]
    (value : T) (touches : LeanDb.Unique T → Bool) (except : Option (LeanDb.Id T)) :
    PgM (Option (LeanDb.Unique T)) := do
  for index in LeanDb.Unique.all T do
    if touches index then
      let (condition, keyArgs) := keyCondition (LeanDb.Unique.columns index)
        (LeanDb.Unique.encodeKey index (LeanDb.Unique.keyOf index value))
      let mut args := keyArgs
      let mut whereSql := condition
      if let some id := except then
        whereSql := whereSql ++ s!" AND id <> {bound args.size}"
        args := args.push (.int64 id.toInt64)
      if (← queryOne? s!"SELECT 1 FROM {quoteIdent (LeanDb.Entity.tableName T)} WHERE {whereSql} LIMIT 1"
          args).isSome then
        return some index
  return none

private def missingReference {T : Type} [LeanDb.Entity T] [keys : LeanDb.HasForeignKey T]
    (value : T) (touches : LeanDb.ForeignKey T → Bool) : PgM (Option (LeanDb.ForeignKey T)) := do
  for key in LeanDb.ForeignKey.all T do
    if touches key then
      if let some id := keys.get key value then
        let table := @LeanDb.Entity.tableName (keys.Target key) (keys.targetEntity key)
        if (← queryOne? s!"SELECT 1 FROM {quoteIdent table} WHERE id = $1" #[.int64 id.toInt64]).isNone then
          return some key
  return none

private def conflict {s T C} [LeanDb.IsSchema s] (storage : EntityStorage s T)
    (declarations : List (LeanDb.Model.Constraint C))
    (index : @LeanDb.Unique T storage.entity storage.unique) : StorageM C :=
  letI := storage.entity
  letI := storage.unique
  letI := storage.indexes
  do
    match declarations.find? (fun item => item.identity == storage.sourceUnique index) with
    | some item => return item.publicFailure
    | none => throw (.unmappedConflict (LeanDb.Unique.metadata index))

private def writeFailure {s T C A} [LeanDb.IsSchema s] (storage : EntityStorage s T)
    (declarations : List (LeanDb.Model.Constraint C)) (err : PgError) : StorageM (Except C A) :=
  letI := storage.entity
  letI := storage.unique
  letI := storage.indexes
  letI := storage.foreignKey
  do
    let table := LeanDb.Entity.tableName T
    if err.tableName? == some table then
      if let some name := err.uniqueConstraint? then
        let physical := (LeanDb.Indexes.indexes T).find? (fun index => Schema.indexName table index == name)
        if let some spec := physical then
          if let some index := (LeanDb.Unique.all T).find?
              (fun index => LeanDb.Unique.identity index == spec.resolvedName table) then
            return .error (← conflict storage declarations index)
          throw (.unmappedConflict {
            identity := spec.resolvedName table
            table
            sourcePaths := spec.columns.toList.map (fun col => LeanDb.Entity.typeName (α := T) ++ "." ++ col)
            columns := spec.columns
            kind := .unique })
      if let some name := err.fkConstraint? then
        if let some key := (LeanDb.ForeignKey.all T).find?
            (fun key => Schema.fkName table (LeanDb.Entity.fieldName (LeanDb.ForeignKey.field key)) == name) then
          throw (.missingReference (LeanDb.ForeignKey.metadata key))
    liftM (m := StorageM) (throw err : PgM (Except C A))

private def insertSql (table : String) (columns : Array LeanDb.ColumnSpec) : String :=
  if columns.isEmpty then s!"INSERT INTO {quoteIdent table} DEFAULT VALUES RETURNING id"
  else
    let names := csv (columns.map (quoteIdent ·.name))
    let placeholders := csv (Array.ofFn (n := columns.size) fun i => bound i.val)
    s!"INSERT INTO {quoteIdent table} ({names}) VALUES ({placeholders}) RETURNING id"

private def insertChildRows {T : Type} [LeanDb.Entity T] (id : Int64)
    (child : LeanDb.ChildLink T) (value : T) : PgM Unit := do
  let childSql := insertSql child.table child.spec.columns
  for (fields, position) in (child.rows value).toList.zipIdx do
    let values := #[LeanDb.Col.int id, LeanDb.Col.int (Int64.ofNat position)] ++ fields
    execUnit childSql (params values)

private def insertEntity {T : Type} [LeanDb.Entity T] (value : T) : PgM (LeanDb.Id T) := do
  let table := LeanDb.Entity.tableName T
  let sql := insertSql table (LeanDb.Entity.columns T)
  let some row ← queryOne? sql (params (LeanDb.Entity.encode value))
    | throw (.protocol "INSERT RETURNING did not return an identity")
  let id : Int64 ← row.getAs 0
  for child in LeanDb.Entity.children (α := T) do
    insertChildRows id child value
  return ⟨id⟩

def EntityStorage.insert {s T C} [LeanDb.IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) (value : T) (declarations : List (LeanDb.Model.Constraint C)) :
    StorageM (Except C (Ontology.Ref T)) :=
  letI := storage.entity
  letI := storage.unique
  letI := storage.foreignKey
  do
    let _ ← (LeanDb.Entity.check T value).mapError (fun failure => StorageFault.invalidRow failure.names)
    -- Match the model's declaration order and avoid consuming an identity for
    -- a conflict already visible in this transaction. SQL constraints decide races.
    if let some index ← liftM (duplicateOf value (fun _ => true) none) then
      return .error (← conflict storage declarations index)
    if let some key ← liftM (missingReference value (fun _ => true)) then
      throw (.missingReference (LeanDb.ForeignKey.metadata key))
    match ← liftM (withSavepoint (insertEntity value)) with
    | .ok id =>
        let ref ← (idToRef id).mapError StorageFault.invalidIdentity
        return .ok ref
    | .error err => writeFailure storage declarations err

def EntityStorage.updateTracked {s T C Scope} [LeanDb.IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) (row : LeanDb.Model.Row Scope T) (patch : LeanDb.Model.Change T)
    (declarations : List (LeanDb.Model.Constraint C)) : StorageM (Except C Bool) :=
  letI := storage.entity
  letI := storage.unique
  letI := storage.foreignKey
  do
    let id ← (refToId row.id).mapError StorageFault.invalidReference
    let some live ← selectModelOne (T := T) (Scope := Scope) " WHERE id = $1 FOR UPDATE" #[.int64 id.toInt64]
      | throw .gone
    let next := patch.apply live.value
    let changed := storage.changedFields patch.fields live.value next
    let fields := LeanDb.Entity.fields (α := T)
    let changedChildren := (LeanDb.Entity.children (α := T)).filter fun child =>
      patch.fields.contains child.field && child.rows live.value != child.rows next
    if !fields.any changed.mem && changedChildren.isEmpty then return .ok false
    let _ ← (LeanDb.Entity.check T next).mapError (fun failure => StorageFault.invalidRow failure.names)
    if let some index ← liftM (duplicateOf next
        (fun index => (LeanDb.Unique.fieldSyms index).any changed.mem) (some id)) then
      return .error (← conflict storage declarations index)
    if let some key ← liftM (missingReference next (fun key => changed.mem (LeanDb.ForeignKey.field key))) then
      throw (.missingReference (LeanDb.ForeignKey.metadata key))
    let writeParentAndChildren : PgM Bool := do
      if fields.any changed.mem then
        let encoded := LeanDb.Entity.encode next
        let mut setters := #[]
        let mut args := #[]
        for (field, index) in fields.toList.zipIdx do
          if changed.mem field then
            setters := setters.push s!"{quoteIdent (LeanDb.Entity.fieldName field)} = {bound args.size}"
            args := args.push (ToPgParam.toPgParam encoded[index]!)
        let sql := s!"UPDATE {quoteIdent (LeanDb.Entity.tableName T)} SET {csv setters} WHERE id = {bound args.size}"
        let updated ← exec sql (args.push (.int64 id.toInt64))
        if updated == 0 then return false
      for child in changedChildren do
        let parentCol := (child.spec.columns.getD 0 default).name
        let _ ← exec s!"DELETE FROM {quoteIdent child.table} WHERE {quoteIdent parentCol} = $1" #[.int64 id.toInt64]
        insertChildRows id.toInt64 child next
      return true
    match ← liftM (withSavepoint writeParentAndChildren) with
    | .ok false => throw .gone
    | .ok true => return .ok true
    | .error err => writeFailure storage declarations err

def EntityStorage.update {s T C Scope} [LeanDb.IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) (row : LeanDb.Model.Row Scope T) (patch : LeanDb.Model.Change T)
    (declarations : List (LeanDb.Model.Constraint C)) : StorageM (Except C Unit) :=
  (·.map (fun _ => ())) <$> EntityStorage.updateTracked storage row patch declarations

def EntityStorage.delete {s T Scope} [LeanDb.IsSchema s] [LeanDb.Model.Entity T]
    (storage : EntityStorage s T) (row : LeanDb.Model.Row Scope T) : StorageM Unit :=
  letI := storage.entity
  letI := storage.referencedBy
  do
    let id ← (refToId row.id).mapError StorageFault.invalidReference
    let sql := s!"DELETE FROM {quoteIdent (LeanDb.Entity.tableName T)} WHERE id = $1"
    match ← liftM (withSavepoint (exec sql #[.int64 id.toInt64])) with
    | .ok 0 => throw .gone
    | .ok _ => pure ()
    | .error err =>
        if let some name := err.fkConstraint? then
          let keys := LeanDb.ReferencedBy.all s T
          if let some key := keys.find? (fun key =>
              err.tableName? == some (LeanDb.ReferencedBy.sourceName key) &&
                Schema.fkName (LeanDb.ReferencedBy.sourceName key) (LeanDb.ReferencedBy.columnName key) == name) then
            throw (.restricted (LeanDb.ReferencedBy.metadata key))
        liftM (throw err : PgM Unit)

end LeanDb.Postgres
