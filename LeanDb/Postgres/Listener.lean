import LeanDb.Model.Concurrency
import LeanDb.Postgres.Pool
import LeanDb.Entity

/-! # PostgreSQL notifications

Each subscription owns one connection, so waiting for notifications never uses a query
pool slot. PostgreSQL registers `LISTEN` before the subscription is returned.
-/

namespace LeanDb.Postgres
open LeanDb.Model (Notification Notifier PubSub Subscription)

private def receive (conn : Conn) (broker : PubSub) (closed : IO.Ref Bool) : IO Unit := do
  -- Periodically wake up so a dropped task can release its dedicated connection.
  while !(← closed.get) && !(← IO.checkCanceled) do
    match ← conn.waitNotificationTimeout 1000 with
    | .ok (some n) => broker.publish n.channel n.payload
    | .ok none => pure ()
    | .error e => throw (IO.userError e.message)

/-- Subscribe to one exact channel using a dedicated connection. Call `Subscription.close`
    to release the connection. Receive operations surface connection failures as IO errors. -/
def Pool.listen (pool : Pool) (channel : String) : IO (Except PgError Subscription) := do
  if let some why := (Notification.mk channel "").validationError then return .error (.config why)
  let conn ← match ← pool.openDedicated with
    | .ok conn => pure conn
    | .error e => return .error e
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
  return .ok {
    recv := observe subscriber.recv
    tryRecv := observe subscriber.tryRecv
    recvTimeout := fun ms => observe (subscriber.recvTimeout ms)
    close
  }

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

end LeanDb.Postgres
