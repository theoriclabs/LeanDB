import Std.Sync.Channel
import Std.Sync.Mutex
import LeanDb.PubSub
import LeanDb.Sql.SchemaGate

/-! # `LeanDb.Database` — Unified `Type 0` `Database S` Handle (`inMemory`, `SQLite`, `Postgres`)

- `Database S : Type 0` provides identical typed operations (`query`, `tx`, `migrate`,
  `subscribe`, `dumpWorld`, `stats`, `close`) across all three backends.
- `inMemory` uses lock-free `IO.Ref (World S)` snapshot reads + a 1-permit `CloseableChannel Unit`
  writer lease (zero Mutex blocking on readers!).
-/

namespace LeanDb

structure DbStats where
  readQueries : Nat := 0
  writeTxs    : Nat := 0
  commits     : Nat := 0
  rollbacks   : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Minimal `Type 0` SQL backend runner (implemented by `Sqlite.Backend` and `Postgres.Backend`). -/
structure SqlRunner where
  dialect     : Sql.Dialect
  readOnly    : Bool := false
  acquireRead : IO (Except DbError (Sql.SqlConn × IO Unit))
  beginWrite  : IO (Except DbError (Sql.SqlConn × (Option TableMask → IO (Except DbError Unit))))
  stats       : IO DbStats
  close       : IO Unit

inductive DbStorage (S : Schema) where
  | memory (ref : IO.Ref (World S)) (lease : Std.CloseableChannel Unit)
      (statsRef : IO.Ref DbStats) (closedRef : IO.Ref Bool)
  | sql (runner : SqlRunner)

/-- Unified `Type 0` handle to an open LeanDB database with schema `S`. -/
structure Database (S : Schema) where
  storage    : DbStorage S
  pubsub     : PubSub
  schemaDefs : Array TableDef
  retired    : IO.Ref Bool
  digest     : String := Sql.schemaDigest schemaDefs

namespace Database

private def readSnapshot (conn : Sql.SqlConn) (action : IO (Except DbError α)) :
    IO (Except DbError α) := do
  let cmd := if conn.dialect == .postgres then "BEGIN ISOLATION LEVEL REPEATABLE READ READ ONLY" else "BEGIN"
  if let .error e ← conn.execDdl cmd then return .error e
  try
    action
  finally
    discard <| conn.execDdl "ROLLBACK"

/-- Open an in-memory `Database S` with lock-free reads and serialized atomic writes. -/
def inMemory (S : Schema) (init : World S := World.empty S) : IO (Database S) := do
  if let .error e := S.validate then throw (IO.userError e.message)
  let lease ← Std.CloseableChannel.new (some 1)
  discard <| EIO.toBaseIO (lease.sync.send ())
  return {
    storage := .memory (← IO.mkRef init) lease (← IO.mkRef {}) (← IO.mkRef false)
    pubsub := ← PubSub.new
    schemaDefs := S.defs
    retired := ← IO.mkRef false
  }

/-- Execute a read-only `Query S Out` against any backend (`inMemory`, `SQLite`, `Postgres`). -/
def query (db : Database S) (q : Query S Out) : IO (Except DbError Out) := do
  if ← db.retired.get then return .error .closed
  match db.storage with
  | .memory ref _ statsRef closedRef =>
    if ← closedRef.get then return .error .closed
    statsRef.modify fun s => { s with readQueries := s.readQueries + 1 }
    let w ← ref.get
    return World.runQuery w q
  | .sql runner =>
    match ← runner.acquireRead with
    | .error e => return .error e
    | .ok (conn, release) =>
      try readSnapshot conn (Sql.execQuery conn q)
      finally release

def queryWithMask (db : Database S) (q : Query S Out) : IO (Except DbError (Out × TableMask)) :=
  db.query q.withMask

/-- Execute an atomic read+write transaction `Tx S Out`. Publishes touched `TableMask` on commit. -/
def tx (db : Database S) (t : Tx S Out) : IO (Except DbError Out) := do
  if ← db.retired.get then return .error .closed
  match db.storage with
  | .memory ref lease statsRef closedRef =>
    if ← closedRef.get then return .error .closed
    let some () ← lease.sync.recv | return .error .closed
    if ← db.retired.get then
      discard <| EIO.toBaseIO (lease.sync.send ())
      return .error .closed
    let res : Except DbError (Out × TableMask) ← try
      statsRef.modify fun s => { s with writeTxs := s.writeTxs + 1 }
      let w ← ref.get
      match World.runTx w t with
      | .ok (out, w', mask) =>
        ref.set w'
        statsRef.modify fun s => { s with commits := s.commits + 1 }
        pure (.ok (out, mask))
      | .error e =>
        statsRef.modify fun s => { s with rollbacks := s.rollbacks + 1 }
        pure (.error e)
    finally
      discard <| EIO.toBaseIO (lease.sync.send ())
    match res with
    | .ok (out, mask) =>
      if !mask.isEmpty then discard <| db.pubsub.publish mask
      return .ok out
    | .error e => return .error e
  | .sql runner =>
    if runner.readOnly then return .error (.readOnly "tx")
    let rec attempt : Nat → IO (Except DbError Out) := fun retries => do
      let retryOrErr (e : DbError) : IO (Except DbError Out) :=
        match retries with
        | r + 1 => do
          if !isRetryableSerializationErr e then return .error e
          -- Back off outside the connection lease so competing writers can finish.
          let delay ← IO.rand 1 (min 128 (2 ^ (16 - r)))
          IO.sleep delay.toUInt32
          attempt r
        | 0 => return .error e
      match ← runner.beginWrite with
      | .error e => return .error e
      | .ok (conn, finish) =>
        if let .error e ← Sql.guardWriter conn db.digest then
          discard <| finish none
          return ← retryOrErr e
        let result ← try Sql.execTxBody conn db.schemaDefs t
          catch e => pure (.error (.backend "tx" e.toString))
        match result with
        | .ok (out, mask) =>
          match ← finish (some mask) with
          | .ok () =>
            if !mask.isEmpty then discard <| db.pubsub.publish mask
            return .ok out
          | .error e => retryOrErr e
        | .error e =>
          discard <| finish none
          retryOrErr e
    attempt 16
where
  isRetryableSerializationErr : DbError → Bool
    | .backend code _ => code == "40001" || code == "40P01"
    | _ => false

/-- Apply a typed `Migration S₁ S₂` transactionally, returning a `Database S₂` over the same storage. -/
def migrate (db : Database S₁) (m : Migration S₁ S₂) : IO (Except DbError (Database S₂)) := do
  if ← db.retired.get then return .error .closed
  if let .error e := S₂.validate then return .error e
  match db.storage with
  | .memory ref lease statsRef closedRef =>
    if ← closedRef.get then return .error .closed
    let some () ← lease.sync.recv | return .error .closed
    if ← db.retired.get then
      discard <| EIO.toBaseIO (lease.sync.send ())
      return .error .closed
    let res ← try
      let w1 ← ref.get
      let result := Migration.applyWorld m w1
      if let .ok _ := result then db.retired.set true
      pure result
    finally
      discard <| EIO.toBaseIO (lease.sync.send ())
    match res with
    | .error e => return .error e
    | .ok w2 =>
      let newLease ← Std.CloseableChannel.new (some 1)
      discard <| EIO.toBaseIO (newLease.sync.send ())
      return .ok {
        storage := .memory (← IO.mkRef w2) newLease statsRef closedRef
        pubsub := db.pubsub
        schemaDefs := S₂.defs
        retired := ← IO.mkRef false
      }
  | .sql runner =>
    if runner.readOnly then return .error (.readOnly "migrate")
    match ← runner.beginWrite with
    | .error e => return .error e
    | .ok (conn, finish) =>
      if let .error e ← Sql.guardWriter conn db.digest true then
        discard <| finish none
        return .error e
      match ← Sql.execMigration conn m with
      | .error e => discard <| finish none; return .error e
      | .ok () =>
        match ← Sql.persistSchemaMeta conn S₂.defs with
        | .error e => discard <| finish none; return .error e
        | .ok () =>
          match ← finish (some TableMask.all) with
          | .error e => return .error e
          | .ok () =>
            db.retired.set true
            discard <| db.pubsub.publish TableMask.all
            return .ok { storage := .sql runner, pubsub := db.pubsub, schemaDefs := S₂.defs, retired := ← IO.mkRef false }

/-- Subscribe to event-driven commit notifications (zero polling while idle). -/
def subscribe (db : Database S) (mask : TableMask := TableMask.empty) : IO Subscription :=
  db.pubsub.subscribe mask

/-- Export the entire current database state as a pure `World S` (for testing, diffing, or `World.saveJson`). -/
def dumpWorld (db : Database S) : IO (Except DbError (World S)) := do
  if ← db.retired.get then return .error .closed
  match db.storage with
  | .memory ref _ _ closedRef =>
    if ← closedRef.get then return .error .closed
    return .ok (← ref.get)
  | .sql runner =>
    match ← runner.acquireRead with
    | .error e => return .error e
    | .ok (conn, release) =>
      try readSnapshot conn (Sql.dumpWorld conn S)
      finally release

def stats (db : Database S) : IO DbStats := do
  match db.storage with
  | .memory _ _ statsRef _ => statsRef.get
  | .sql runner => runner.stats

def close (db : Database S) : IO Unit := do
  if ← db.retired.get then return ()
  db.pubsub.closeAll
  match db.storage with
  | .memory _ lease _ closedRef =>
    closedRef.set true
    discard <| EIO.toBaseIO lease.close
  | .sql runner => runner.close

end Database
end LeanDb
