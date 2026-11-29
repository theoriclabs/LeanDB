import LeanDb.Model.Metadata

/-! # Entity revision watermarks

`Query.entityRevision T` reads the latest finalized revision in the same snapshot as
other reads. It starts at zero. Each successful model command advances each touched
entity once, after the requests finish. A changed insert, update, patch or delete,
or a claim that returns a row, touches that entity. Unique conflicts, unchanged
updates, empty claims and ordinary row locks leave the counter alone.

SQL counters are durable and roll back with their enclosing transaction, including
when a nested command releases a savepoint. PostgreSQL delivers events at the
outer commit. PostgreSQL's `verify` or `Gate.apply` provisions the revision registry
for existing schemas. For local notifications use `Memory.runWithPubSub` or
`Native.runCommandWithPubSub`. Give each local database or store its own broker.
`Notifier.listenInvalidations (Invalidation.entityName T)` filters stale
watermarks. Re-read a snapshot after subscribing and when notified.

Generated model deletes visit cascade children through model requests and advance
each affected entity. Database-triggered changes, direct use of low-level storage
operations (including database-side cascades), and external SQL writes fall outside
the revision contract. When mixing these with model commands, refresh affected
views explicitly for external writes. For database-side cascades triggered by a
low-level model delete, depend on the root entity's watermark as well.
-/


namespace LeanDb.Model
open Ontology

/-- A committed entity revision. The scope is the PostgreSQL schema for PostgreSQL
    events. Local brokers are owned by the application and use no scope. -/
structure Invalidation where
  entity : String
  revision : Nat
  scope : Option String := none
  deriving Repr, BEq

namespace Invalidation

def entityName (T : Type) [Entity T] : String := (HasTypeId.typeId (α := T)).name

/-- PostgreSQL uses a fixed transport channel and routes by entity and schema in the
    payload. Local subscriptions also use this channel when the entity's logical
    channel exceeds the portable transport limit. -/
def transportChannel : String := "leandb_inv"

def channel (entity : String) : String :=
  let logical := "leandb:inv:" ++ entity
  if logical.utf8ByteSize ≤ 63 && !logical.contains (Char.ofNat 0) then logical else transportChannel

def encode (event : Invalidation) : String :=
  (Lean.Json.mkObj [
    ("entity", .str event.entity),
    ("revision", Codec.nat.encode event.revision),
    ("scope", event.scope.elim .null Lean.Json.str)]).compress

def decode (payload : String) : Except String Invalidation := do
  let json ← Lean.Json.parse payload
  let entity ← json.getObjValAs? String "entity"
  let revision ← (Codec.nat.decode (← json.getObjVal? "revision")).mapError
    fun _ => "invalid entity revision"
  unless revision > 0 && revision ≤ int64Max.toNat do throw "entity revision out of range"
  let scope ← match ← json.getObjVal? "scope" with
    | .null => pure none
    | .str scope => pure (some scope)
    | _ => throw "invalid invalidation scope"
  return { entity, revision, scope }

end Invalidation
end LeanDb.Model
