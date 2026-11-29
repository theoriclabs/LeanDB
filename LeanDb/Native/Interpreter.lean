import LeanDb.Native.Operations
import LeanDb.Native.Resources
import LeanDb.Model.Concurrency

/-! # The SQLite backend for model programs

Implements the model's `Interpreter` on LeanDB's typed IR: a command program runs in one
writer transaction (`Txn`), a query program in one read snapshot (`Read`). Each request is
lowered to its hook (`LeanDb.Native.Operations`) on the exact storage the request carries;
`Txn.denote`/`Read.denote` give the pure meaning of the same program.

The program must be at the native family: generalize a `DB`/`Query` definition with
`derive_requirements f` and run `f.withResources f.Requirements.infer args`. -/

namespace LeanDb.Native
open LeanDb
open LeanDb.Model (StorageRequest Program Interpreter Notification PubSub Invalidation)

/-- Lower one request and identify the entity it actually touched. -/
private def trackedRequest {s : Type} [IsSchema s] {σ ε : Type} (fault : StorageFault → ε) :
    {A : Type} → StorageRequest (storageResources s) σ .command A →
    Txn σ s ε (A × Option String)
  | _, @StorageRequest.find _ _ _ _ inst storage reference =>
      letI := inst
      match storage.find reference with
      | .error why => Txn.throw (fault (.invalidReference why))
      | .ok read => (·, none) <$> Txn.ofRead read
  | _, @StorageRequest.findBy _ _ _ _ _ inst storage _ lookup key => do
      let _ : LeanDb.Model.Entity _ := inst
      match ← Txn.ofRead (storage.findBy lookup key) with
      | .ok row => return (row, none)
      | .error why => Txn.throw (fault why)
  | _, @StorageRequest.select _ _ _ _ inst storage => do
      let _ : LeanDb.Model.Entity _ := inst
      match ← Txn.ofRead storage.select with
      | .ok rows => return (rows, none)
      | .error why => Txn.throw (fault why)
  | _, @StorageRequest.queryPage _ _ _ _ inst storage filters order limit cursor =>
      letI := inst
      (·, none) <$> (Txn.ofRead (storage.queryPage filters order limit cursor)).orAbort fault
  | _, @StorageRequest.viewPage _ _ _ _ _ inst storage projection filters order limit cursor =>
      letI := inst
      (·, none) <$> (Txn.ofRead (storage.viewPage projection filters order limit cursor)).orAbort fault
  | _, @StorageRequest.joinViewPage _ _ _ _ _ _ _ _ _ base joined storage targets _ column join source target filters order limit cursor =>
      letI := base
      letI := joined
      (·, none) <$> (Txn.ofRead (storage.joinViewPage targets column join source target filters order limit cursor)).orAbort fault
  | _, @StorageRequest.queryCount _ _ _ _ _ storage filters =>
      (·, none) <$> (Txn.ofRead (storage.queryCount filters)).orAbort fault
  | _, @StorageRequest.queryDistinct _ _ _ _ _ _ storage column filters =>
      (·, none) <$> (Txn.ofRead (storage.queryDistinct column filters)).orAbort fault
  | _, @StorageRequest.linkField _ _ _ _ _ _ _ _ _ _ _ link targets _ column parent =>
      match link.project targets column parent with
      | .error why => Txn.throw (fault (.invalidReference why))
      | .ok read => (·, none) <$> Txn.ofRead read
  | _, @StorageRequest.insert _ _ T _ inst storage value conflicts => do
      let _ : LeanDb.Model.Entity T := inst
      let result ← storage.insert value conflicts fault
      return (result, result.toOption.map fun _ => Invalidation.entityName T)
  | _, @StorageRequest.update _ _ T _ inst storage row patch conflicts => do
      let _ : LeanDb.Model.Entity T := inst
      let result ← storage.updateTracked row patch conflicts fault
      let entity := if result.toOption == some true then some (Invalidation.entityName T) else none
      return (result.map fun _ => (), entity)
  | _, @StorageRequest.delete _ _ T inst storage row => do
      let _ : LeanDb.Model.Entity T := inst
      storage.delete row fault
      return ((), some (Invalidation.entityName T))
  | _, @StorageRequest.lockRows _ _ _ inst storage ids =>
      letI := inst
      (·, none) <$> storage.lockRows ids fault
  | _, @StorageRequest.claimNext _ _ T inst storage => do
      let _ : LeanDb.Model.Entity T := inst
      match ← Txn.ofRead storage.claimNext with
      | .ok row => return (row, row.map fun _ => Invalidation.entityName T)
      | .error why => Txn.throw (fault why)
  | _, @StorageRequest.claimNextWhere _ _ T _ inst _wire storage _ column expected => do
      let _ : LeanDb.Model.Entity T := inst
      match ← Txn.ofRead (storage.claimNextWhere column expected) with
      | .ok row => return (row, row.map fun _ => Invalidation.entityName T)
      | .error why => Txn.throw (fault why)
  | _, @StorageRequest.entityRevision _ _ _ T inst _storage =>
      letI := inst
      (·, none) <$> Txn.ofRead (s := s) (.entityRevision (Invalidation.entityName T))
  | _, .notify channel payload =>
      match (Notification.mk channel payload).validationError with
      | some why => Txn.throw (fault (.invalidNotification why))
      | none => pure ((), none)

private def finalizeRevision {s : Type} [IsSchema s] {σ ε : Type}
    (fault : StorageFault → ε) (entity : String) : Txn σ s ε Notification := do
  let revision ← Txn.bumpEntityRevision entity
  let event : Invalidation := { entity, revision }
  let notification : Notification := ⟨Invalidation.channel entity, event.encode⟩
  if let some why := notification.validationError then
    Txn.throw (fault (.invalidNotification why))
  else
    return notification

/-- Interpret an individual request. Program runners batch revisions across requests. -/
def commandRequest {s : Type} [IsSchema s] {σ ε A : Type} (fault : StorageFault → ε)
    (req : StorageRequest (storageResources s) σ .command A) : Txn σ s ε A := do
  let (value, entity) ← trackedRequest fault req
  if let some entity := entity then discard <| finalizeRevision fault entity
  return value

private structure Pending where
  manual : Array Notification := #[]
  entities : List String := []

private def batchRequest {s : Type} [IsSchema s] {σ : Type} :
    {A : Type} → StorageRequest (storageResources s) σ .command A →
    StateT Pending (Txn σ s StorageFault) A
  | _, .notify channel payload =>
      let notification : Notification := { channel, payload }
      match notification.validationError with
      | some why => StateT.lift (Txn.throw (.invalidNotification why))
      | none => modify fun pending => { pending with manual := pending.manual.push notification }
  | _, req => do
      let (value, entity) ← StateT.lift (trackedRequest id req)
      if let some entity := entity then
        modify fun pending =>
          if pending.entities.contains entity then pending
          else { pending with entities := entity :: pending.entities }
      return value

private def commandBatch {s : Type} [IsSchema s] {σ A : Type}
    (program : Program (storageResources s) .command σ A) :
    Txn σ s StorageFault (A × List Notification) := do
  let (value, pending) ← (program.run ⟨batchRequest⟩).run {}
  let automatic ← (pending.entities.mergeSort (· ≤ ·)).mapM (finalizeRevision id)
  return (value, pending.manual.toList ++ automatic)

/-- One read request in a snapshot. -/
def queryRequest {s : Type} [IsSchema s] {Scope : Type} :
    {A : Type} → StorageRequest (storageResources s) Scope .query A → ExceptT StorageFault (Read s) A
  | _, @StorageRequest.find _ _ _ _ inst storage reference =>
      letI := inst
      match storage.find reference with
      | .error why => throw (.invalidReference why)
      | .ok read => liftM read
  | _, @StorageRequest.findBy _ _ _ _ _ inst storage _ lookup key =>
      letI := inst
      ExceptT.mk (storage.findBy lookup key)
  | _, @StorageRequest.select _ _ _ _ inst storage =>
      letI := inst
      ExceptT.mk storage.select
  | _, @StorageRequest.queryPage _ _ _ _ inst storage filters order limit cursor =>
      letI := inst
      ExceptT.mk (storage.queryPage filters order limit cursor)
  | _, @StorageRequest.viewPage _ _ _ _ _ inst storage projection filters order limit cursor =>
      letI := inst
      ExceptT.mk (storage.viewPage projection filters order limit cursor)
  | _, @StorageRequest.joinViewPage _ _ _ _ _ _ _ _ _ base joined storage targets _ column join source target filters order limit cursor =>
      letI := base
      letI := joined
      ExceptT.mk (storage.joinViewPage targets column join source target filters order limit cursor)
  | _, @StorageRequest.queryCount _ _ _ _ _ storage filters =>
      ExceptT.mk (storage.queryCount filters)
  | _, @StorageRequest.queryDistinct _ _ _ _ _ _ storage column filters =>
      ExceptT.mk (storage.queryDistinct column filters)
  | _, @StorageRequest.linkField _ _ _ _ _ _ _ _ _ _ _ link targets _ column parent =>
      match link.project targets column parent with
      | .error why => throw (.invalidReference why)
      | .ok read => liftM read
  | _, @StorageRequest.entityRevision _ _ _ T inst _storage =>
      letI := inst
      liftM (Read.entityRevision (s := s) (Invalidation.entityName T))

/-- The writer backend. -/
def commandInterpreter {s : Type} [IsSchema s] {σ ε : Type} (fault : StorageFault → ε) :
    Interpreter (Txn σ s ε) (storageResources s) .command σ :=
  ⟨commandRequest fault⟩

/-- The snapshot backend. -/
def queryInterpreter {s : Type} [IsSchema s] {Scope : Type} :
    Interpreter (ExceptT StorageFault (Read s)) (storageResources s) .query Scope :=
  ⟨queryRequest⟩

/-- A command program as one transaction. -/
def Program.toTxn {s : Type} [IsSchema s] {σ A : Type}
    (program : Program (storageResources s) .command σ A) : Txn σ s StorageFault A :=
  Prod.fst <$> commandBatch program

/-- A query program as one snapshot read. -/
def Program.toRead {s : Type} [IsSchema s] {Scope A : Type}
    (program : Program (storageResources s) .query Scope A) : Read s (Except StorageFault A) :=
  (program.run queryInterpreter).run

/-- Run a command program in one writer transaction. A `StorageFault` rolls it back.
    Use `runCommandWithPubSub` to deliver notifications to an in-process broker. -/
def runCommand {s : Type} [IsSchema s] {A : Type}
    (program : {σ : Type} → Program (storageResources s) .command σ A) :
    Db (Except DbFault (Except StorageFault A)) :=
  Txn.run fun {σ} => Program.toTxn (program (σ := σ))

/-- Run a command in a top-level writer transaction. After `COMMIT`, publish
    manual notifications and automatic invalidations to `pubsub`. A fault discards
    the buffer. An existing transaction is rejected because releasing a savepoint
    cannot publish. -/
def runCommandWithPubSub {s : Type} [IsSchema s] {A : Type}
    (pubsub : PubSub)
    (program : {σ : Type} → Program (storageResources s) .command σ A) :
    Db (Except DbFault (Except StorageFault A)) := do
  let conn ← read
  if (← conn.txDepth.get) != 0 then
    return .error (.io "runCommandWithPubSub requires a top-level writer transaction")
  match ← Txn.run fun {σ} => commandBatch (program (σ := σ)) with
  | .error dbFault => return .error dbFault
  | .ok (.error storageFault) => return .ok (.error storageFault)
  | .ok (.ok (value, notifications)) =>
      pubsub.publishAll notifications
      return .ok (.ok value)

/-- Run a query program in one read snapshot. -/
def runQuery {s : Type} [IsSchema s] {A : Type}
    (program : Program (storageResources s) .query Unit A) : Db (Except DbFault (Except StorageFault A)) :=
  Read.run (Program.toRead program)

end LeanDb.Native
