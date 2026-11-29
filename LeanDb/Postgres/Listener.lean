import LeanDb.Model.Concurrency
import LeanDb.Postgres.Pool
import LeanDb.Postgres.Schema

/-! # PostgreSQL notifications

Each subscription owns one connection, so waiting for notifications never uses a query
pool slot. PostgreSQL registers `LISTEN` before the subscription is returned.
-/

namespace LeanDb.Postgres
open LeanDb.Model (Notification Notifier PubSub Subscription Invalidation InvalidationFeed)

private def receive (conn : Conn) (broker : PubSub) (closed : IO.Ref Bool) : IO Unit := do
  -- Periodically wake up so a dropped task can release its dedicated connection.
  while !(← closed.get) && !(← IO.checkCanceled) do
    match ← conn.waitNotificationTimeout 1000 with
    | .ok (some n) => broker.publish n.channel n.payload
    | .ok none => pure ()
    | .error e => throw (IO.userError e.message)

private def Pool.listenWith (pool : Pool) (channel : String) (setup : PgM α) :
    IO (Except PgError (Subscription × α)) := do
  if let some why := (Notification.mk channel "").validationError then return .error (.config why)
  let conn ← match ← pool.openDedicated with
    | .ok conn => pure conn
    | .error e => return .error e
  let context ← match ← PgM.run conn setup with
    | .ok value => pure value
    | .error e =>
        conn.close
        return .error e
  if let .error e ← conn.execSimple s!"LISTEN {LeanDb.quoteIdent channel}" then
    conn.close
    return .error e
  let broker ← PubSub.new
  let subscriber ← broker.listen channel
  let closed ← IO.mkRef false
  let failure ← IO.mkRef (none : Option IO.Error)
  let task ← IO.asTask (prio := .dedicated) do
    try receive conn broker closed
    catch e => failure.set (some e)
    finally
      subscriber.close
      conn.close
  let observe (next : IO (Option Notification)) : IO (Option Notification) := do
    if ← closed.get then return none
    let result ← next
    if ← closed.get then return none
    if result.isNone then
      if let some e ← failure.get then throw e
    return result
  let close : IO Unit := do
    let alreadyClosed ← closed.modifyGet fun value => (value, true)
    unless alreadyClosed do
      subscriber.close
      conn.cancelWait
    discard <| IO.wait task
  return .ok ({
    recv := observe subscriber.recv
    tryRecv := observe subscriber.tryRecv
    recvTimeout := fun ms => observe (subscriber.recvTimeout ms)
    close
  }, context)

/-- Subscribe to one exact channel using a dedicated connection. Call `Subscription.close`
    to release the connection. Receive operations surface connection failures as IO errors. -/
def Pool.listen (pool : Pool) (channel : String) : IO (Except PgError Subscription) :=
  (·.map Prod.fst) <$> pool.listenWith channel (pure ())

/-- Subscribe to one entity in the pool's PostgreSQL schema. The fixed wire channel
    is shared by all schemas in the database. -/
def Pool.listenInvalidations (pool : Pool) (entity : String) : IO (Except PgError Subscription) := do
  match ← pool.listenWith Invalidation.transportChannel Schema.currentSchema with
  | .error e => return .error e
  | .ok (sub, schema) => return .ok (← sub.invalidations entity (some schema))

/-- Listen for every entity in the pool's PostgreSQL schema on one dedicated connection. -/
def Pool.listenAllInvalidations (pool : Pool) : IO (Except PgError Subscription) := do
  match ← pool.listenWith Invalidation.transportChannel Schema.currentSchema with
  | .error error => return .error error
  | .ok (sub, schema) => return .ok (← sub.invalidationsWhere (fun _ => true) (some schema))

/-- Open one server-owned feed with any number of in-process subscribers. -/
def Pool.openInvalidationFeed (pool : Pool) : IO (Except PgError InvalidationFeed) := do
  match ← pool.listenAllInvalidations with
  | .error error => return .error error
  | .ok source => return .ok (← InvalidationFeed.ofSubscription source)

private def publish (pool : Pool) (channel payload : String) : IO (Except PgError Unit) := do
  if let some why := (Notification.mk channel payload).validationError then return .error (.config why)
  pool.withConn (execUnit "SELECT pg_catalog.pg_notify($1, $2)" #[.text channel, .text payload])

private def orThrow (action : IO (Except PgError α)) : IO α := do
  match ← action with
  | .ok value => return value
  | .error e => throw (IO.userError e.message)

/-- Use the PostgreSQL pool through the backend-agnostic pub/sub interface. -/
def Pool.asNotifier (pool : Pool) : Notifier where
  listen := fun channel => orThrow (pool.listen channel)
  publish := fun channel payload => orThrow (publish pool channel payload)
  listenInvalidations := fun entity => orThrow (pool.listenInvalidations entity)

end LeanDb.Postgres
