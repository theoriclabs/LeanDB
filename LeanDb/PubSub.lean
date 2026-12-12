import Std.Sync.Channel
import Std.Sync.Mutex
import Std.Async.Select
import Std.Async.Timer
import LeanDb.Table

/-! # In-Process Event-Driven `PubSub` Commit Bus (`Law 5` — Zero Polling)

Every committed transaction on `Twin`, `SQLite`, or `Postgres` (`LISTEN/NOTIFY` bridge)
publishes a `CommitEvent` carrying the `TableMask` of modified tables.
Subscribers filter by `TableMask` and block on `Std.CloseableChannel` with zero CPU
and zero SQL queries while idle.
-/

namespace LeanDb

/-- Commit notification delivered to subscribers whenever a transaction modifies matching tables. -/
structure CommitEvent where
  seq            : UInt64
  modifiedTables : TableMask
  timestampMs    : Int64
  deriving Repr, BEq, Inhabited

/-- Live event subscription handle (`recv`, `tryRecv`, `recvTimeout`, `close`). -/
structure Subscription where
  recv        : IO (Option CommitEvent)
  tryRecv     : IO (Option CommitEvent)
  recvTimeout : Nat → IO (Option CommitEvent)
  close       : IO Unit

private structure SubEntry where
  id     : UInt64
  filter : TableMask
  ch     : Std.CloseableChannel CommitEvent

private structure PubSubState where
  nextSeq : UInt64 := 1
  nextSub : UInt64 := 1
  closed  : Bool := false
  subs    : Array SubEntry := #[]

/-- Thread-safe in-process commit bus shared by all backends (`Twin`, `SQLite`, `Postgres`). -/
structure PubSub where
  private state : Std.Mutex PubSubState

namespace PubSub

def new : IO PubSub := do
  return { state := ← Std.Mutex.new {} }

/-- Publish a commit touching `modifiedTables`. Only subscribers whose filter is empty
    or intersects `modifiedTables` are woken. Returns the monotonic commit sequence number. -/
def publish (ps : PubSub) (modifiedTables : TableMask) : IO UInt64 := do
  if modifiedTables.isEmpty then
    return ← ps.state.atomically do return (← get).nextSeq
  let nowMs ← IO.monoMsNow
  let (ev, targets) ← ps.state.atomically do
    let st ← get
    if st.closed then return ({ seq := st.nextSeq, modifiedTables, timestampMs := Int64.ofNat nowMs }, #[])
    let seq := st.nextSeq
    set { st with nextSeq := seq + 1 }
    let ev : CommitEvent := { seq, modifiedTables, timestampMs := Int64.ofNat nowMs }
    let targets := st.subs.filter fun s =>
      s.filter.isEmpty || s.filter.intersects modifiedTables
    return (ev, targets)
  for sub in targets do
    discard <| EIO.toBaseIO (sub.ch.sync.send ev)
  return ev.seq

/-- Subscribe to commit events touching any table in `filter` (empty filter = all commits). -/
def subscribe (ps : PubSub) (filter : TableMask := TableMask.empty)
    (capacity : Option Nat := some 256) : IO Subscription := do
  let ch ← Std.CloseableChannel.new capacity
  let (id, alreadyClosed) ← ps.state.atomically do
    let st ← get
    if st.closed then return (0, true)
    let id := st.nextSub
    set { st with nextSub := id + 1, subs := st.subs.push { id, filter, ch } }
    return (id, false)
  if alreadyClosed then
    discard <| EIO.toBaseIO ch.close
  let recv : IO (Option CommitEvent) := ch.sync.recv
  let tryRecv : IO (Option CommitEvent) := ch.sync.tryRecv
  let recvTimeout : Nat → IO (Option CommitEvent) := fun timeoutMs => do
    if let some ev ← ch.sync.tryRecv then return some ev
    if timeoutMs == 0 then return none
    if ← ch.isClosed then return none
    Std.Async.Async.block do
      let sleepSel ← Std.Async.Selector.sleep (Std.Time.Millisecond.Offset.ofNat timeoutMs)
      Std.Async.Selectable.one #[
        Std.Async.Selectable.case ch.recvSelector fun ev => pure ev,
        Std.Async.Selectable.case sleepSel fun () => pure none
      ]
  let close : IO Unit := do
    ps.state.atomically do
      modify fun st => { st with subs := st.subs.filter (·.id != id) }
    discard <| EIO.toBaseIO ch.close
  return { recv, tryRecv, recvTimeout, close }

/-- Close the bus and wake all waiting subscribers with `none`. Idempotent. -/
def closeAll (ps : PubSub) : IO Unit := do
  let subs ← ps.state.atomically do
    let st ← get
    set { st with closed := true, subs := #[] }
    return st.subs
  for sub in subs do
    discard <| EIO.toBaseIO sub.ch.close

end PubSub
end LeanDb
