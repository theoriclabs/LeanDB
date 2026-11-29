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
open LeanDb.Model (StorageRequest Program Interpreter Notification PubSub)

/-- One storage request in a writer transaction. A `StorageFault` aborts through `fault`,
which rolls back the whole transaction. -/
def commandRequest {s : Type} [IsSchema s] {σ ε : Type} (fault : StorageFault → ε) :
    {A : Type} → StorageRequest (storageResources s) σ .command A → Txn σ s ε A
  | _, @StorageRequest.find _ _ _ _ inst storage reference =>
      letI := inst
      match storage.find reference with
      | .error why => Txn.throw (fault (.invalidReference why))
      | .ok read => Txn.ofRead read
  | _, @StorageRequest.findBy _ _ _ _ _ inst storage _ lookup key => do
      letI := inst
      match ← Txn.ofRead (storage.findBy lookup key) with
      | .ok row => pure row
      | .error why => Txn.throw (fault why)
  | _, @StorageRequest.select _ _ _ _ inst storage => do
      letI := inst
      match ← Txn.ofRead storage.select with
      | .ok rows => pure rows
      | .error why => Txn.throw (fault why)
  | _, @StorageRequest.linkField _ _ _ _ _ _ _ _ _ _ _ link targets _ column parent =>
      match link.project targets column parent with
      | .error why => Txn.throw (fault (.invalidReference why))
      | .ok read => Txn.ofRead read
  | _, @StorageRequest.insert _ _ _ _ inst storage value conflicts =>
      letI := inst
      storage.insert value conflicts fault
  | _, @StorageRequest.update _ _ _ _ inst storage row patch conflicts =>
      letI := inst
      storage.update row patch conflicts fault
  | _, @StorageRequest.delete _ _ _ inst storage row =>
      letI := inst
      storage.delete row fault
  | _, @StorageRequest.lockRows _ _ _ inst storage ids =>
      letI := inst
      storage.lockRows ids fault
  | _, @StorageRequest.claimNext _ _ _ inst storage => do
      letI := inst
      match ← Txn.ofRead storage.claimNext with
      | .ok row => pure row
      | .error why => Txn.throw (fault why)
  | _, @StorageRequest.claimNextWhere _ _ _ _ inst _wire storage _ column expected => do
      letI := inst
      match ← Txn.ofRead (storage.claimNextWhere column expected) with
      | .ok row => pure row
      | .error why => Txn.throw (fault why)
  | _, @StorageRequest.notify _ _ channel payload =>
      match (Notification.mk channel payload).validationError with
      | some why => Txn.throw (fault (.invalidNotification why))
      | none => pure ()

/-- One storage request in a writer transaction, buffering `notify` requests so they can be
published to a `PubSub` broker only after `COMMIT` succeeds. -/
private def commandRequestWithPubSub {s : Type} [IsSchema s] {σ ε : Type} (fault : StorageFault → ε) :
    {A : Type} → StorageRequest (storageResources s) σ .command A →
    StateT (Array Notification) (Txn σ s ε) A
  | _, @StorageRequest.notify _ _ channel payload =>
      let notification : Notification := { channel, payload }
      match notification.validationError with
      | some why => StateT.lift (Txn.throw (fault (.invalidNotification why)))
      | none => modify fun pending => pending.push notification
  | _, req =>
      StateT.lift (commandRequest fault req)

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
  | _, @StorageRequest.linkField _ _ _ _ _ _ _ _ _ _ _ link targets _ column parent =>
      match link.project targets column parent with
      | .error why => throw (.invalidReference why)
      | .ok read => liftM read

/-- The writer backend. -/
def commandInterpreter {s : Type} [IsSchema s] {σ ε : Type} (fault : StorageFault → ε) :
    Interpreter (Txn σ s ε) (storageResources s) .command σ :=
  ⟨commandRequest fault⟩

/-- The writer backend with transactional `notify` buffering. -/
private def commandInterpreterWithPubSub {s : Type} [IsSchema s] {σ ε : Type} (fault : StorageFault → ε) :
    Interpreter (StateT (Array Notification) (Txn σ s ε)) (storageResources s) .command σ :=
  ⟨commandRequestWithPubSub fault⟩

/-- The snapshot backend. -/
def queryInterpreter {s : Type} [IsSchema s] {Scope : Type} :
    Interpreter (ExceptT StorageFault (Read s)) (storageResources s) .query Scope :=
  ⟨queryRequest⟩

/-- A command program as one transaction. -/
def Program.toTxn {s : Type} [IsSchema s] {σ A : Type}
    (program : Program (storageResources s) .command σ A) : Txn σ s StorageFault A :=
  program.run (commandInterpreter id)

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

/-- Run a command program in a top-level writer transaction and publish its `notify`
    messages to `pubsub` after `COMMIT` succeeds. Any fault discards the buffered messages.
    An existing transaction is rejected because releasing a savepoint cannot publish. -/
def runCommandWithPubSub {s : Type} [IsSchema s] {A : Type}
    (pubsub : PubSub)
    (program : {σ : Type} → Program (storageResources s) .command σ A) :
    Db (Except DbFault (Except StorageFault A)) := do
  let conn ← read
  if (← conn.txDepth.get) != 0 then
    return .error (.io "runCommandWithPubSub requires a top-level writer transaction")
  match ← Txn.run fun {σ} => ((program (σ := σ)).run (commandInterpreterWithPubSub id)).run #[] with
  | .error dbFault => return .error dbFault
  | .ok (.error storageFault) => return .ok (.error storageFault)
  | .ok (.ok (value, notifications)) =>
      pubsub.publishAll notifications.toList
      return .ok (.ok value)

/-- Run a query program in one read snapshot. -/
def runQuery {s : Type} [IsSchema s] {A : Type}
    (program : Program (storageResources s) .query Unit A) : Db (Except DbFault (Except StorageFault A)) :=
  Read.run (Program.toRead program)

end LeanDb.Native
