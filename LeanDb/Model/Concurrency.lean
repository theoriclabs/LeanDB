import LeanDb.Model.Invalidation
import Std.Sync.Channel
import Std.Sync.Mutex
import Std.Async.Select
import Std.Async.Timer

/-! # Backend-agnostic notifications and in-process pub/sub

Portable concurrency primitives for `StorageRequest.notify` and out-of-band listeners:

* `Notification` — a `(channel, payload)` message.
* `Subscription` — a live receiver handle (`recv`, `tryRecv`, `recvTimeout`, `close`).
* `Notifier` — backend-agnostic `publish` and `listen` capabilities (`PubSub.asNotifier`
  for Memory/SQLite, `Pool.asNotifier` for PostgreSQL).
* `PubSub` — thread-safe in-process broker for the Memory and SQLite backends.

The portable import closure includes the invalidation codec and `Std`. -/

namespace LeanDb.Model

/-- A message published on a named channel (PostgreSQL `NOTIFY`, SQLite/Memory `PubSub`). -/
structure Notification where
  channel : String
  payload : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Validate the channel and payload against the portable PostgreSQL wire limits. -/
def Notification.validationError (notification : Notification) : Option String :=
  let nul := Char.ofNat 0
  if notification.channel.isEmpty || notification.channel.utf8ByteSize > 63 ||
      notification.channel.contains nul then
    some "notification channel must be 1–63 UTF-8 bytes and contain no NUL"
  else if notification.payload.utf8ByteSize >= 8000 || notification.payload.contains nul then
    some "notification payload must be fewer than 8000 UTF-8 bytes and contain no NUL"
  else none

/-- A live subscription to notifications on a channel.
    Backends supply this handle: `PubSub.listen` in-process (Memory/SQLite) and
    `LeanDb.Postgres.Listener` over a dedicated `LISTEN` connection. -/
structure Subscription where
  /-- Block until the next notification arrives, or `none` if the subscription is closed. -/
  recv : IO (Option Notification)
  /-- Non-blocking poll: `some n` if a notification is already buffered, `none` otherwise. -/
  tryRecv : IO (Option Notification)
  /-- Wait up to `timeoutMs` milliseconds for the next notification; `none` on timeout or close. -/
  recvTimeout : Nat → IO (Option Notification)
  /-- Unsubscribe and release backend resources. Idempotent. -/
  close : IO Unit

/-- Receive only newer watermarks for this entity and scope. Each subscription
    keeps its own watermark, so concurrent local publishers may deliver out of order. -/
def Subscription.invalidationsWhere (sub : Subscription) (acceptEntity : String → Bool)
    (scope : Option String := none) : IO Subscription := do
  let watermarks ← Std.Mutex.new (∅ : Std.TreeMap String Nat)
  let accept (notice : Notification) : IO Bool := do
    let .ok event := Invalidation.decode notice.payload | return false
    if !acceptEntity event.entity || event.scope != scope then return false
    watermarks.atomically do
      let current ← get
      if event.revision ≤ (current.get? event.entity).getD 0 then return false
      set (current.insert event.entity event.revision)
      return true
  let next (action : IO (Option Notification)) : IO (Option Notification) := do
    repeat
      let some notice ← action | return none
      if ← accept notice then return some notice
  let recvTimeout (timeoutMs : Nat) : IO (Option Notification) := do
    if timeoutMs == 0 then return ← next sub.tryRecv
    let deadline := (← IO.monoMsNow) + timeoutMs
    repeat
      let some notice ← sub.recvTimeout (deadline - (← IO.monoMsNow)) | return none
      if ← accept notice then return some notice
      if (← IO.monoMsNow) ≥ deadline then return none
  return { recv := next sub.recv, tryRecv := next sub.tryRecv, recvTimeout, close := sub.close }

/-- Subscribe to one entity's monotonically advancing watermarks. -/
def Subscription.invalidations (sub : Subscription) (entity : String)
    (scope : Option String := none) : IO Subscription :=
  sub.invalidationsWhere (· == entity) scope

/-- Backend-agnostic pub/sub capability (`PubSub.asNotifier` for Memory/SQLite,
    `Pool.asNotifier` for PostgreSQL). -/
structure Notifier where
  /-- Publish one notification immediately (outside a transaction). -/
  publish : String → String → IO Unit
  /-- Subscribe to notifications on `channel`. -/
  listen : String → IO Subscription
  /-- Subscribe to committed watermarks for an entity's `Invalidation.entityName`.
      Install the listener before doing the initial snapshot read. -/
  listenInvalidations : String → IO Subscription := fun entity => do
    (← listen (Invalidation.channel entity)).invalidations entity

private structure Subscriber where
  id : Nat
  accepts : Notification → Bool
  ch : Std.CloseableChannel Notification

private structure PubSub.State where
  nextId : Nat := 0
  subscribers : Array Subscriber := #[]

/-- Thread-safe in-process pub/sub broker for the in-memory and SQLite backends.
    Each subscriber gets an unbounded FIFO channel; `close` is idempotent. -/
structure PubSub where
  private mk ::
  private state : Std.Mutex PubSub.State

namespace PubSub

/-- Create a new empty in-process pub/sub broker. -/
def new : IO PubSub := do
  return ⟨← Std.Mutex.new {}⟩

/-- Publish one committed batch in order. Identical notifications in the same batch are
    delivered once, matching PostgreSQL's transactional `NOTIFY` behavior. -/
def publishAll (ps : PubSub) (notifications : List Notification) : IO Unit := do
  for n in notifications do
    if let some why := n.validationError then throw (IO.userError why)
  ps.state.atomically do
    let mut subscribers := (← get).subscribers
    for n in notifications.eraseDups do
      subscribers ← subscribers.filterM fun sub => do
        if !sub.accepts n then return true
        if ← sub.ch.trySend n then return true
        -- A bounded receiver is disconnected on overflow so it can resync.
        discard <| EIO.toBaseIO sub.ch.close
        return false
    modify fun st => { st with subscribers }

/-- Publish one notification to every active subscriber on `channel`. -/
def publish (ps : PubSub) (channel payload : String) : IO Unit :=
  ps.publishAll [{ channel, payload }]

private def listenWhere (ps : PubSub) (accepts : Notification → Bool)
    (capacity : Option Nat) : IO Subscription := do
  let ch ← Std.CloseableChannel.new capacity
  let id ← ps.state.atomically do
    let st ← get
    let id := st.nextId
    set { st with nextId := id + 1, subscribers := st.subscribers.push { id, accepts, ch } }
    return id
  let recv : IO (Option Notification) := ch.sync.recv
  let tryRecv : IO (Option Notification) := ch.sync.tryRecv
  let recvTimeout : Nat → IO (Option Notification) := fun timeoutMs => do
    if let some n ← ch.sync.tryRecv then
      return some n
    if timeoutMs == 0 then
      return none
    if ← ch.isClosed then
      return none
    Std.Async.Async.block do
      let sleepSel ← Std.Async.Selector.sleep (Std.Time.Millisecond.Offset.ofNat timeoutMs)
      Std.Async.Selectable.one #[
        Std.Async.Selectable.case ch.recvSelector fun n => pure n,
        Std.Async.Selectable.case sleepSel fun () => pure none
      ]
  let close : IO Unit := do
    ps.state.atomically do
      modify fun st => { st with subscribers := st.subscribers.filter (·.id != id) }
    discard <| EIO.toBaseIO ch.close
  return { recv, tryRecv, recvTimeout, close }

/-- Subscribe to notifications on `channel`. Notifications published after registration
    are delivered in FIFO order. -/
def listen (ps : PubSub) (channel : String) : IO Subscription := do
  if let some why := (Notification.mk channel "").validationError then throw (IO.userError why)
  ps.listenWhere (·.channel == channel) none

/-- Close every active subscription on this broker. -/
def closeAll (ps : PubSub) : IO Unit := do
  let subs ← ps.state.atomically do
    let st ← get
    set { st with subscribers := #[] }
    return st.subscribers
  for sub in subs do
    discard <| EIO.toBaseIO sub.ch.close

/-- View this broker through the backend-agnostic `Notifier` interface. -/
def asNotifier (ps : PubSub) : Notifier where
  publish := ps.publish
  listen := ps.listen

end PubSub

/-- A server-owned feed shares one upstream listener among many independent entity sets.
    Each subscriber has a bounded queue. A closed or overflowing subscriber must resync. -/
structure InvalidationFeed where
  /-- Register before reading the initial snapshot. An empty entity set receives no events. -/
  subscribe : List String → IO Subscription
  /-- Close the upstream listener and every downstream subscriber. -/
  close : IO Unit

/-- Start fan-out from a subscription already restricted to the server's scope. -/
def InvalidationFeed.ofSubscription (source : Subscription) : IO InvalidationFeed := do
  let broker ← PubSub.new
  let closed ← Std.Mutex.new false
  let task ← IO.asTask (prio := .dedicated) do
    try
      repeat
        let some notice ← source.recv | break
        broker.publish notice.channel notice.payload
    finally
      closed.atomically do
        set true
        broker.closeAll
      source.close
  return {
    subscribe := fun entities => closed.atomically do
      if ← get then throw (IO.userError "invalidation feed is closed")
      broker.listenWhere (fun notice =>
        match Invalidation.decode notice.payload with
        | .ok event => entities.contains event.entity
        | .error _ => false) (some 256)
    close := do
      source.close
      discard <| IO.wait task
  }

end LeanDb.Model
