import LeanDb.Model.Request
import LeanDb.Model.Concurrency

/-! # The in-memory backend

A reference interpreter of the storage requests (`Interpreter Engine portableStorage …`): rows
are stored as the JSON of each entity's row representation and decoded (with every check)
on each read. It follows the same storage semantics as SQLite (`LeanDb.Native`):

* identities count up per entity from 1 and are never reused;
* `select` and `linkField` answer in identity order; `linkField` names each target once;
* a clash with one of the request's declared constraints is a conflict value and writes
  nothing; `update` checks only constraints over fields whose stored value changes;
* a reference field naming no row is a `missingReference` fault, and deleting a row that is
  still referenced is a `restricted` fault (cascades are the generated `T.delete`'s, which
  deletes the referencing rows first);
* a stored value the codec refuses is a `decode` fault, never a value.

Faults abort the run: `run` returns no store, as a native transaction rolls back. It is a
test and reference backend, not a proof of SQLite's behavior. -/

namespace LeanDb.Model.Memory
open Ontology

structure Key where
  entity : TypeId
  scope : String
  id : String
  deriving BEq, DecidableEq, Repr

structure Store where
  rows : List (Key × Lean.Json) := []
  next : List (TypeId × Nat) := []
  /-- Reference fields of each entity written so far: field name and target entity. -/
  references : List (TypeId × List (String × TypeId)) := []
  /-- Join projections answered (`linkField`), for tests. -/
  projectionReads : Nat := 0
  /-- Last finalized revision per entity. -/
  revisions : List (String × Nat) := []
  /-- Entities touched by the current command. -/
  pendingRevisions : List String := []
  /-- Notifications emitted by the latest successful `run`, in delivery order. -/
  notifications : List Notification := []

inductive Fault where
  | decode (errors : ValidationErrors)
  | invalidReference (why : String)
  | invalidNotification (why : String)
  | invalidQuery (why : String)
  /-- The row a write names is no longer there. -/
  | gone
  | revisionExhausted (entity : String)
  /-- A reference field names no row. -/
  | missingReference (entity field : String)
  /-- A delete is restricted: a row of `entity` still references it through `field`. -/
  | restricted (entity field : String)
  /-- A stored edge names a target row that is not there. -/
  | danglingLink
  /-- A declared constraint with no fields. -/
  | unsupportedConstraint (identity : String)
  deriving Repr

/-- The machine code, shared with LeanDB's native `StorageFault.code` where they agree. -/
def Fault.code : Fault → String
  | .decode _ => "storage.decode"
  | .invalidReference _ => "identity.invalid_reference"
  | .invalidNotification _ => "storage.invalid_notification"
  | .invalidQuery _ => "storage.invalid_query"
  | .gone => "storage.gone"
  | .revisionExhausted _ => "storage.revision_exhausted"
  | .missingReference .. => "storage.missing_reference"
  | .restricted .. => "storage.restricted"
  | .danglingLink => "storage.dangling_link"
  | .unsupportedConstraint _ => "storage.unsupported_constraint"

abbrev Engine := StateT Store (Except Fault)

private def key [HasTypeId T] (ref : Ref T) : Key := ⟨HasTypeId.typeId (α := T), ref.scope.value, ref.key⟩

private def liftChecked (result : Validation A) : Engine A :=
  match result with | .ok value => pure value | .error errors => throw (.decode errors)

/-- The reference fields of `T`, from its derived field metadata. -/
private def referencesOf [Entity T] : List (String × TypeId) :=
  (Domain.fields (T := T)).filterMap fun field => match field.kind with
    | .reference target => some (field.name, target)
    | _ => none

private def isOptionalReference [Entity T] (field : String) : Bool :=
  match (Entity.recordRepresentation (T := T)).schema with
  | .named _ _ (.record fields) | .record fields =>
    match fields.lookup field with
    | some (.option _) => true
    | _ => false
  | _ => false

/-- Find a stored reference in its bare integer, structured, or tagged optional form. -/
private def referencedKey (json : Lean.Json) (field : String) (target : TypeId) : Option Key := do
  let value ← (json.getObjVal? field).toOption
  let value ← if (value.getObjValAs? String "tag").toOption == some "some" then
    (value.getObjVal? "value").toOption
    else some value
  if let some id := jsonPositiveInteger? value then return ⟨target, "default", id⟩
  let scope ← (value.getObjValAs? String "scope").toOption
  let id ← (value.getObjValAs? String "key").toOption
  return ⟨target, scope, id⟩

private def entityName [Entity T] : String := Invalidation.entityName T

def Store.entityRevision (store : Store) (entity : String) : Nat :=
  ((store.revisions.find? (·.1 == entity)).map Prod.snd).getD 0

private def touch [Entity T] : Engine Unit :=
  modify fun store =>
    let entity := entityName (T := T)
    if store.pendingRevisions.contains entity then store
    else { store with pendingRevisions := entity :: store.pendingRevisions }

private def finalizeRevisions : Engine Unit := do
  let entities := (← get).pendingRevisions.mergeSort (· ≤ ·)
  for entity in entities do
    let store ← get
    let revision := store.entityRevision entity + 1
    unless revision ≤ int64Max.toNat do throw (.revisionExhausted entity)
    let event : Invalidation := { entity, revision }
    let notification : Notification := ⟨Invalidation.channel entity, event.encode⟩
    if let some why := notification.validationError then throw (.invalidNotification why)
    set { store with
      revisions := (entity, revision) :: store.revisions.filter (·.1 != entity)
      notifications := notification :: store.notifications }
  modify fun store => { store with pendingRevisions := [] }

def lookup [Entity T] (ref : Ref T) : Engine (Option (Row Scope T)) := do
  match (← get).rows.find? (fun item => item.1 == key ref) with
  | none => pure none
  | some (_, json) =>
    let value ← liftChecked ((Entity.recordRepresentation (T := T)).decode json)
    pure (some (Trusted.row ref value))

private def conflict (json : Lean.Json) (identity : TypeId) (excluding : Option Key)
    (constraints : List (Constraint E)) : Engine (Option E) := do
  let rows := (← get).rows
  for constraint in constraints do
    if constraint.fields.isEmpty then throw (Fault.unsupportedConstraint constraint.identity)
    let matchesRow := fun (row : Key × Lean.Json) => row.1.entity == identity && excluding != some row.1 &&
      constraint.fields.all (fun field => match json.getObjVal? field, row.2.getObjVal? field with
        | .ok a, .ok b => a == b | _, _ => false)
    if rows.any matchesRow then return some constraint.publicFailure
  return none

/-- Every reference field of the new value names a stored row; records `T`'s references. -/
private def checkReferences [Entity T] (json : Lean.Json) : Engine Unit := do
  let identity := HasTypeId.typeId (α := T)
  let references := referencesOf (T := T)
  let store ← get
  for (field, target) in references do
    match referencedKey json field target with
    | some target => unless store.rows.any (·.1 == target) do throw (.missingReference (entityName (T := T)) field)
    | none =>
      let absent := (json.getObjVal? field).toOption == some (Lean.Json.mkObj [("tag", .str "none")])
      unless absent && isOptionalReference (T := T) field do
        throw (.missingReference (entityName (T := T)) field)
  unless store.references.any (·.1 == identity) do
    set { store with references := store.references ++ [(identity, references)] }

private def putRow [Entity T] (ref : Ref T) (value : T) : Engine Unit :=
  modify fun store => { store with rows := store.rows.filter (fun row => row.1 != key ref) ++
    [(key ref, (Entity.recordRepresentation (T := T)).encode value)] }

private def insertRow [Entity T] (value : T) : Engine (Ref T) := do
  let identity := HasTypeId.typeId (α := T)
  let store ← get
  let next := (store.next.find? (fun entry => entry.1 == identity)).map Prod.snd |>.getD 1
  let ref ← liftChecked (Ref.parse (T := T) (toString next))
  putRow ref value
  modify fun store => { store with next := store.next.filter (fun entry => entry.1 != identity) ++ [(identity, next + 1)] }
  return ref

private def storedEntityRows [Entity T] : Engine (List (Key × Lean.Json)) := do
  let identity := HasTypeId.typeId (α := T)
  return (← get).rows.filter (fun row => row.1.entity == identity)
    |>.mergeSort (fun a b => a.1.id.toNat?.getD 0 ≤ b.1.id.toNat?.getD 0)

private def decodeRow [Entity T] (stored : Key × Lean.Json) : Engine (Row Scope T) := do
  let (rowKey, json) := stored
  let ref ← liftChecked (Ref.parse (T := T) rowKey.id rowKey.scope)
  let value ← liftChecked ((Entity.recordRepresentation (T := T)).decode json)
  return Trusted.row ref value

/-- Every stored row of one entity, decoded through its row representation, by numeric id. -/
def entityRows [Entity T] : Engine (List (Row Scope T)) := do
  (← storedEntityRows (T := T)).mapM decodeRow

private def checkedQuery (result : Except String A) : Engine A :=
  liftM (result.mapError Fault.invalidQuery)

private def prepareFilters {T : Type} {resources : StorageResources}
    {storage : resources.entity T} (filters : List (ColFilter resources storage)) :
    Except String (List (T → Except String Bool)) :=
  filters.mapM fun filter => do
    let predicate ← filter.op.encode filter.column
    return fun row => do
      let value ← filter.column.encode (filter.column.path.get row)
      return predicate.matches value

private def matchingRows [Entity T] (filters : List (T → Except String Bool)) :
    Engine (List (Row Scope T)) := do
  (← entityRows (Scope := Scope)).filterM fun row =>
    checkedQuery (filters.allM (· row.value))

private def queryPageBy {T Scope A : Type} {resources : StorageResources}
    {storage : resources.entity T} [Entity T] (filters : List (ColFilter resources storage))
    (order : OrderSpec resources storage) (limit : Nat) (cursor : Option PageCursor)
    (project : Row Scope T → Engine (Option A)) : Engine (PageResult A) := do
  let filters ← checkedQuery (prepareFilters (T := T) filters)
  let after ← checkedQuery (cursor.mapM fun cursor => do
    return (cursor.sortVal, ← cursor.validate order.column))
  let limit := min limit maxPageLimit
  if limit == 0 then return { rows := #[], nextCursor := none }
  let rows ← matchingRows (T := T) (Scope := Scope) filters
  let keyed ← checkedQuery (rows.mapM fun row => do
    let value ← order.column.encode (order.column.path.get row.value)
    return ((value, row.id.key.toNat?.getD 0), row))
  let keyed := keyed.filter fun (key, _) =>
    after.all (fun after => order.dir.compareKeys key after == .gt)
  let ordered := keyed.mergeSort fun a b => (order.dir.compareKeys a.1 b.1).isLE
  let mut selected := #[]
  for (key, row) in ordered do
    if let some value ← project row then
      selected := selected.push ((key.1, row.id.key), value)
      if selected.size > limit then break
  let page ← checkedQuery (PageResult.ofWindow limit selected (fun (key, _) => .ok ⟨key.1, key.2⟩))
  return page.map Prod.snd

/-- Each join leg's targets, indexed once per request; a base row then walks the legs,
    supplying one argument of the row constructor per leg. A missing target drops the row of
    an INNER (`.required`) leg and supplies `none` for a LEFT (`.optional`) leg. -/
private def prepareJoins {T R A : Type} {resources : StorageResources} {storage : resources.entity T} :
    ViewJoins resources storage R A → Engine (T → R → Engine (Option A))
  | .done => pure fun _ row => pure (some row)
  | @ViewJoins.join _ _ _ U _ B _ _ _ instU _targets fk _column kind target rest => do
    let _ : Entity U := instU
    let identity := HasTypeId.typeId (α := U)
    let targets := (← get).rows.foldl (fun (index : Std.HashMap (String × String) Lean.Json) (key, json) =>
      if key.entity == identity then index.insert (key.scope, key.id) json else index) {}
    let next ← prepareJoins rest
    return fun row build => do
      let matched := (kind.ref (fk.get row)).bind fun ref =>
        targets[(ref.scope.value, ref.key)]?.map (ref, ·)
      let projected : Option B ← matched.mapM fun (ref, json) => do
        let value ← liftChecked ((Entity.recordRepresentation (T := U)).decode json)
        return target.get ref value
      match kind.project projected with
      | none => return none
      | some value => next row (build value)

private def projectView {T R A Scope : Type} {resources : StorageResources}
    {storage : resources.entity T} (projection : ViewProjection resources storage R)
    (joins : ViewJoins resources storage R A) : Engine (Row Scope T → Engine (Option A)) := do
  let legs ← prepareJoins joins
  return fun row => legs row.value (projection.get row.id row.value)

private def queryCount {T : Type} {resources : StorageResources}
    {storage : resources.entity T} [Entity T] (filters : List (ColFilter resources storage)) : Engine Nat := do
  let filters ← checkedQuery (prepareFilters (T := T) filters)
  return (← matchingRows (T := T) (Scope := Unit) filters).length

private def queryDistinct {T V : Type} {resources : StorageResources}
    {storage : resources.entity T} [Entity T] (column : QueryColumn resources storage V)
    (filters : List (ColFilter resources storage)) : Engine (Array V) := do
  let filters ← checkedQuery (prepareFilters (T := T) filters)
  let rows ← matchingRows (T := T) (Scope := Unit) filters
  let keyed ← checkedQuery (rows.mapM fun row => do
    let value := column.path.get row.value
    return (← column.encode value, value))
  let ordered := keyed.mergeSort fun a b => (OrderDir.asc.compareValues a.1 b.1).isLE
  return (ordered.eraseDupsBy (fun a b => a.1 == b.1) |>.map Prod.snd).toArray

/-- A row still referenced by another row cannot be deleted. -/
private def checkUnreferenced (target : Key) : Engine Unit := do
  let store ← get
  for (source, references) in store.references do
    for (field, entity) in references do
      unless entity == target.entity do continue
      if store.rows.any (fun row => row.1.entity == source && referencedKey row.2 field entity == some target) then
        throw (.restricted source.name field)

/-- One storage request, at any access. -/
def request {resources : StorageResources} {Scope : Type} {access : Access} :
    {A : Type} → StorageRequest resources Scope access A → Engine A
  | _, @StorageRequest.find _ _ _ T inst _storage ref => do
    let _ : Entity T := inst
    lookup (Scope := Scope) ref
  | _, @StorageRequest.findBy _ _ _ T _ inst _storage unique _lookup probe => do
    let _ : Entity T := inst
    let rows ← entityRows (Scope := Scope) (T := T)
    return rows.find? fun row => unique.equal (unique.key row.value) probe
  | _, @StorageRequest.select _ _ _ T inst _storage => do
    let _ : Entity T := inst
    entityRows (Scope := Scope) (T := T)
  | _, @StorageRequest.queryPage _ _ _ T inst _storage filters order limit cursor =>
    let _ : Entity T := inst
    queryPageBy filters order limit cursor (fun row => pure (some row))
  | _, @StorageRequest.viewPage _ _ _ T _ _ inst _storage projection joins filters order limit cursor => do
    let _ : Entity T := inst
    let project ← projectView (Scope := Scope) projection joins
    queryPageBy filters order limit cursor project
  | _, @StorageRequest.viewOne _ _ _ T _ _ inst _storage projection joins id filters => do
    let _ : Entity T := inst
    if let some ref := id then
      if let .error errors := Ref.parse (T := T) ref.key ref.scope.value then
        throw (.invalidReference (String.intercalate ", " (errors.toList.map (·.code))))
      unless ref.scope.value == "default" do throw (.invalidReference "identity.storage_scope_mismatch")
    let filters ← checkedQuery (prepareFilters (T := T) filters)
    let project ← projectView (Scope := Scope) projection joins
    let rows ← matchingRows (T := T) (Scope := Scope) filters
    for row in rows do
      if id.all (· == row.id) then
        if let some value ← project row then return some value
    return none
  | _, @StorageRequest.queryCount _ _ _ T inst _storage filters =>
    let _ : Entity T := inst
    queryCount (T := T) filters
  | _, @StorageRequest.queryDistinct _ _ _ T _ inst _storage column filters =>
    let _ : Entity T := inst
    queryDistinct column filters
  | _, @StorageRequest.linkField _ _ _ E _P T V instE instT _edges link _proof _targets field _column parent => do
    let _ : Entity E := instE
    let _ : Entity T := instT
    let edges ← entityRows (Scope := Scope) (T := E)
    let targets := (edges.filter fun edge => link.parent edge.value == parent).map (link.target ·.value)
    -- Each target once, by numeric id (the native plan's ORDER BY target id).
    let distinct := targets.foldl (fun acc ref => if acc.any (· == ref) then acc else acc ++ [ref]) []
    let ordered := distinct.mergeSort fun a b => a.key.toNat?.getD 0 ≤ b.key.toNat?.getD 0
    modify fun store => { store with projectionReads := store.projectionReads + 1 }
    let mut values : List V := []
    for ref in ordered do
      let .some row ← lookup (Scope := Scope) ref | throw Fault.danglingLink
      values := values ++ [field.get row.value]
    return values
  | _, @StorageRequest.insert _ _ T _ inst _storage value conflicts => do
    let _ : Entity T := inst
    let identity := HasTypeId.typeId (α := T)
    let json := (Entity.recordRepresentation (T := T)).encode value
    match ← conflict json identity none conflicts with
    | some failure => return .error failure
    | none =>
      checkReferences (T := T) json
      let ref ← insertRow value
      touch (T := T)
      return .ok ref
  | _, @StorageRequest.update _ _ T _ inst _storage row patch conflicts => do
    let _ : Entity T := inst
    let .some current ← lookup (Scope := Scope) row.id | throw Fault.gone
    let updated := patch.apply current.value
    let codec := Entity.recordRepresentation (T := T)
    let before := codec.encode current.value
    let json := codec.encode updated
    -- Only fields the change names and whose stored value differs are written or checked.
    let changed := patch.fields.filter fun field =>
      match before.getObjVal? field, json.getObjVal? field with
      | .ok a, .ok b => a != b
      | _, _ => true
    if changed.isEmpty then return .ok ()
    let touched := conflicts.filter fun c => c.fields.any changed.contains
    match ← conflict json (HasTypeId.typeId (α := T)) (some (key row.id)) touched with
    | some failure => return .error failure
    | none =>
      checkReferences (T := T) json
      putRow row.id updated
      touch (T := T)
      return .ok ()
  | _, @StorageRequest.delete _ _ T inst _storage row => do
    let _ : Entity T := inst
    let identity := key row.id
    unless (← get).rows.any (·.1 == identity) do throw Fault.gone
    checkUnreferenced identity
    modify fun store => { store with rows := store.rows.filter (fun row => row.1 != identity) }
    touch (T := T)
  | _, @StorageRequest.lockRows _ _ T inst _storage ids => do
    let _ : Entity T := inst
    for ref in ids do
      if let .error errors := Ref.parse (T := T) ref.key ref.scope.value then
        throw (.invalidReference (String.intercalate ", " (errors.toList.map (·.code))))
      unless ref.scope.value == "default" do throw (.invalidReference "identity.storage_scope_mismatch")
    let ordered := ids.eraseDups.mergeSort fun a b => a.key.toNat?.getD 0 ≤ b.key.toNat?.getD 0
    return (← ordered.mapM (lookup (Scope := Scope))).filterMap id
  | _, @StorageRequest.claimNext _ _ T inst _storage => do
    let _ : Entity T := inst
    let row ← (← storedEntityRows (T := T)).head?.mapM decodeRow
    if row.isSome then touch (T := T)
    return row
  | _, @StorageRequest.claimNextWhere _ _ T V inst wire _storage field _column expected => do
    let _ : Entity T := inst
    let codec := @Wire.codec V wire
    let expected := codec.encode expected
    for stored in ← storedEntityRows (T := T) do
      let row ← decodeRow (Scope := Scope) (T := T) stored
      if codec.encode (field.get row.value) == expected then
        touch (T := T)
        return some row
    return none
  | _, @StorageRequest.entityRevision _ _ _ T inst _storage => do
    let _ : Entity T := inst
    return (← get).entityRevision (entityName (T := T))
  | _, @StorageRequest.notify _ _ channel payload => do
    let notification : Notification := { channel, payload }
    if let some why := notification.validationError then throw (.invalidNotification why)
    modify fun store => { store with notifications := notification :: store.notifications }

/-- The in-memory backend as an interpreter, for any family (its evidence is not used). -/
def interpreter {resources : StorageResources} {access : Access} {Scope : Type} :
    Interpreter Engine resources access Scope := ⟨request⟩

/-- Run a program. A fault discards every write. -/
def run {resources : StorageResources} {access : Access} {Scope A : Type}
    (program : Program resources access Scope A) (store : Store := {}) : Except Fault (A × Store) := do
  let action : Engine A := do
    let value ← program.run interpreter
    finalizeRevisions
    return value
  let (value, after) ← action.run { store with notifications := [], pendingRevisions := [] }
  return (value, { after with notifications := after.notifications.reverse.eraseDups })

/-- Run a program and, on commit (`.ok`), publish every notification it emitted to `pubsub`.
    A fault discards every write and publishes nothing. -/
def runWithPubSub {resources : StorageResources} {access : Access} {Scope A : Type}
    (pubsub : PubSub) (program : Program resources access Scope A) (store : Store := {}) :
    IO (Except Fault (A × Store)) := do
  match run program store with
  | .error fault => return .error fault
  | .ok (value, after) =>
    pubsub.publishAll after.notifications
    return .ok (value, after)

end LeanDb.Model.Memory
