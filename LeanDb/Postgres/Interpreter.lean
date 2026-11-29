import LeanDb.Native.Resources
import LeanDb.Model.Concurrency
import LeanDb.Postgres.Operations
import LeanDb.Postgres.Pool

/-! The same schema witnesses and generalized model programs used by SQLite can run on
PostgreSQL. A storage fault rolls back the program; a declared unique conflict remains
a program value. Each query uses a single read-only snapshot. -/

namespace LeanDb.Postgres

open LeanDb.Model (StorageRequest Program Interpreter Notification)
open LeanDb.Native (storageResources StorageFault)

private def commandRequest {s Scope : Type} [LeanDb.IsSchema s] :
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
  | _, @StorageRequest.linkField _ _ _ _ _ _ _ _ _ _ _ link targets _ column parent =>
      LinkEvidence.project link targets column parent
  | _, @StorageRequest.insert _ _ _ _ inst storage value conflicts =>
      letI := inst
      EntityStorage.insert storage value conflicts
  | _, @StorageRequest.update _ _ _ _ inst storage row patch conflicts =>
      letI := inst
      EntityStorage.update storage row patch conflicts
  | _, @StorageRequest.delete _ _ _ inst storage row =>
      letI := inst
      EntityStorage.delete storage row
  | _, @StorageRequest.lockRows _ _ _ inst storage ids =>
      letI := inst
      EntityStorage.lockRows storage ids
  | _, @StorageRequest.claimNext _ _ _ inst storage =>
      letI := inst
      EntityStorage.claimNext storage
  | _, @StorageRequest.claimNextWhere _ _ _ _ inst _ storage _ column expected =>
      letI := inst
      EntityStorage.claimNextWhere storage column expected
  | _, .notify channel payload => do
      if let some why := (Notification.mk channel payload).validationError then
        throw (.invalidNotification why)
      liftM (execUnit "SELECT pg_catalog.pg_notify($1, $2)" #[.text channel, .text payload])

private def commandInterpreter {s Scope : Type} [LeanDb.IsSchema s] :
    Interpreter StorageM (storageResources s) .command Scope :=
  ⟨commandRequest⟩

private def queryInterpreter {s Scope : Type} [LeanDb.IsSchema s] :
    Interpreter StorageM (storageResources s) .query Scope :=
  (commandInterpreter (s := s) (Scope := Scope)).toQuery

private def transact (body : StorageM A) : PgM (LeanDb.Tx StorageFault A) :=
  (fun outcome => match outcome with
    | .ok value => .commit value
    | .error fault => .abort fault) <$> body.run

def runCommand {s A : Type} [LeanDb.IsSchema s]
    (program : {Scope : Type} → Program (storageResources s) .command Scope A) :
    PgM (Except StorageFault A) :=
  transaction (transact ((program (Scope := LeanDb.Model.OpScope)).run commandInterpreter))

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
