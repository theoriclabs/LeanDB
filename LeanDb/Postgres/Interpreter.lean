import LeanDb.Native.Resources
import LeanDb.Model.Concurrency
import LeanDb.Postgres.Operations
import LeanDb.Postgres.Pool

/-! The same schema witnesses and generalized model programs used by SQLite can run on
PostgreSQL. A storage fault rolls back the program; a declared unique conflict remains
a program value. Each query uses a single read-only snapshot. -/

namespace LeanDb.Postgres

open LeanDb.Model (StorageRequest Program Interpreter Notification Invalidation)
open LeanDb.Native (storageResources StorageFault)

private def readRevision (entity : String) : PgM Nat := do
  let schema ← Schema.currentSchema
  unless ← Schema.relationExists schema Schema.entityRevisionsTable do return 0
  let registry := Schema.qualified schema Schema.entityRevisionsTable
  let some row ← queryOne? s!"SELECT revision FROM {registry} WHERE entity = $1" #[.text entity]
    | return 0
  liftExcept (row.getAs 0)

/-- Advance distinct entity watermarks in a common lock order immediately before
    committing the model command. PostgreSQL holds the row locks until commit. -/
private def finalizeRevisions (entities : List String) : StorageM Unit := do
  if entities.isEmpty then return
  let schema ← liftM Schema.currentSchema
  let registry := Schema.qualified schema Schema.entityRevisionsTable
  for entity in entities.mergeSort (· ≤ ·) do
    let some row ← liftM (queryOne?
      (s!"INSERT INTO {registry} AS current_revision (entity, revision) VALUES ($1, 1) " ++
        "ON CONFLICT (entity) DO UPDATE SET revision = current_revision.revision + 1 RETURNING revision")
      #[.text entity]) | liftM (throw (.protocol "missing LeanDB entity revision") : PgM Unit)
    let revision : Nat ← liftM (liftExcept (row.getAs 0) : PgM Nat)
    let event : Invalidation := { entity, revision, scope := some schema }
    let notice : Notification := ⟨Invalidation.transportChannel, event.encode⟩
    if let some why := notice.validationError then throw (.invalidNotification why)
    liftM (execUnit "SELECT pg_catalog.pg_notify($1, $2)" #[.text notice.channel, .text notice.payload])

private def commandRequest {s Scope : Type} [LeanDb.IsSchema s]
    (touch : String → StorageM Unit) :
    {A : Type} → StorageRequest (storageResources s) Scope .command A → StorageM A
  | _, @StorageRequest.find _ _ _ _ inst storage reference =>
      letI := inst
      EntityStorage.find storage reference
  | _, @StorageRequest.findBy _ _ _ _ _ inst storage _ lookup key =>
      letI := inst
      EntityStorage.findBy storage lookup key
  | _, @StorageRequest.select _ _ _ _ inst storage =>
      letI := inst
      EntityStorage.select storage
  | _, @StorageRequest.queryPage _ _ _ _ inst storage filters order limit cursor =>
      letI := inst
      EntityStorage.queryPage storage filters order limit cursor
  | _, @StorageRequest.viewPage _ _ _ _ _ inst storage projection filters order limit cursor =>
      letI := inst
      EntityStorage.viewPage storage projection filters order limit cursor
  | _, @StorageRequest.joinViewPage _ _ _ _ _ _ _ _ _ base joined storage targets _ column join source target filters order limit cursor =>
      letI := base
      letI := joined
      EntityStorage.joinViewPage storage targets column join source target filters order limit cursor
  | _, @StorageRequest.queryCount _ _ _ _ _ storage filters =>
      EntityStorage.queryCount storage filters
  | _, @StorageRequest.queryDistinct _ _ _ _ _ _ storage column filters =>
      EntityStorage.queryDistinct storage column filters
  | _, @StorageRequest.linkField _ _ _ _ _ _ _ _ _ _ _ link targets _ column parent =>
      LinkEvidence.project link targets column parent
  | _, @StorageRequest.insert _ _ T _ inst storage value conflicts => do
      let _ : LeanDb.Model.Entity T := inst
      let result ← EntityStorage.insert storage value conflicts
      if result.isOk then touch (Invalidation.entityName T)
      return result
  | _, @StorageRequest.update _ _ T _ inst storage row patch conflicts => do
      let _ : LeanDb.Model.Entity T := inst
      let result ← EntityStorage.updateTracked storage row patch conflicts
      if result.toOption == some true then touch (Invalidation.entityName T)
      return result.map fun _ => ()
  | _, @StorageRequest.delete _ _ T inst storage row => do
      let _ : LeanDb.Model.Entity T := inst
      EntityStorage.delete storage row
      touch (Invalidation.entityName T)
  | _, @StorageRequest.lockRows _ _ _ inst storage ids =>
      letI := inst
      EntityStorage.lockRows storage ids
  | _, @StorageRequest.claimNext _ _ T inst storage => do
      let _ : LeanDb.Model.Entity T := inst
      let row ← EntityStorage.claimNext storage
      if row.isSome then touch (Invalidation.entityName T)
      return row
  | _, @StorageRequest.claimNextWhere _ _ T _ inst _ storage _ column expected => do
      let _ : LeanDb.Model.Entity T := inst
      let row ← EntityStorage.claimNextWhere storage column expected
      if row.isSome then touch (Invalidation.entityName T)
      return row
  | _, @StorageRequest.entityRevision _ _ _ T inst _storage =>
      letI := inst
      liftM (readRevision (Invalidation.entityName T))
  | _, .notify channel payload => do
      if let some why := (Notification.mk channel payload).validationError then
        throw (.invalidNotification why)
      liftM (execUnit "SELECT pg_catalog.pg_notify($1, $2)" #[.text channel, .text payload])

private def commandInterpreter {s Scope : Type} [LeanDb.IsSchema s]
    (touch : String → StorageM Unit) :
    Interpreter StorageM (storageResources s) .command Scope :=
  ⟨commandRequest touch⟩

private def queryInterpreter {s Scope : Type} [LeanDb.IsSchema s] :
    Interpreter StorageM (storageResources s) .query Scope :=
  (commandInterpreter (s := s) (Scope := Scope) (fun _ => pure ())).toQuery

private def transact (body : StorageM A) : PgM (LeanDb.Tx StorageFault A) :=
  (fun outcome => match outcome with
    | .ok value => .commit value
    | .error fault => .abort fault) <$> body.run

def runCommand {s A : Type} [LeanDb.IsSchema s]
    (program : {Scope : Type} → Program (storageResources s) .command Scope A) :
    PgM (Except StorageFault A) :=
  transaction <| transact do
    let touched ← IO.mkRef ([] : List String)
    let touch : String → StorageM Unit := fun entity =>
      touched.modify fun entities =>
        if entities.contains entity then entities else entity :: entities
    let value ← (program (Scope := LeanDb.Model.OpScope)).run (commandInterpreter touch)
    finalizeRevisions (← touched.get)
    return value

def runQuery {s A : Type} [LeanDb.IsSchema s]
    (program : Program (storageResources s) .query Unit A) :
    PgM (Except StorageFault A) :=
  readOnlyTransaction (transact (program.run queryInterpreter))

def runCommandOn {s A : Type} [LeanDb.IsSchema s] (pool : Pool)
    (program : {Scope : Type} → Program (storageResources s) .command Scope A) :
    IO (Except LeanDb.DbFault (Except StorageFault A)) :=
  (·.mapError PgError.toDbFault) <$> pool.withConn (runCommand program)

def runQueryOn {s A : Type} [LeanDb.IsSchema s] (pool : Pool)
    (program : Program (storageResources s) .query Unit A) :
    IO (Except LeanDb.DbFault (Except StorageFault A)) :=
  (·.mapError PgError.toDbFault) <$> pool.withConn (runQuery program)

end LeanDb.Postgres
