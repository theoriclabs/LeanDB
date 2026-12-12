import SQLite
import Std.Sync.Mutex
import Std.Sync.Channel
import LeanDb.Database

/-! # SQLite WAL Connection Pool (1 Serialized Writer + N Concurrent Readers)

Enforces LeanDB v1.0 SQLite production defaults:
- `PRAGMA journal_mode = WAL`
- `PRAGMA synchronous = NORMAL`
- `PRAGMA foreign_keys = ON`
- `PRAGMA busy_timeout = <busyTimeoutMs>`
- `{ readOnly := true }` immutable snapshot mode (zero write locks, zero WAL mutation)

-/

namespace LeanDb.Sqlite

open LeanDb

structure SqliteOptions where
  readOnly      : Bool            := false
  readerCount   : Nat             := 4
  busyTimeoutMs : Int32           := 5000
  deriving Repr, BEq, Inhabited

/-- Low-level SQLite connection pool: one mutex-serialized writer + channel-pooled concurrent readers. -/
structure SqlitePool where
  path        : System.FilePath
  readOnly    : Bool
  writerMu    : Option (Std.Mutex SQLite)
  readerCh    : Std.CloseableChannel SQLite
  readerConns : Array SQLite
  statsMu     : Std.Mutex DbStats
  closedRef   : IO.Ref Bool

namespace SqlitePool

private def configureConn (conn : SQLite) (readOnly : Bool) (busyMs : Int32) : IO Unit := do
  conn.busyTimeout busyMs
  conn.exec "PRAGMA foreign_keys = ON;"
  if !readOnly then
    conn.exec "PRAGMA journal_mode = WAL;"
    conn.exec "PRAGMA synchronous = NORMAL;"
    conn.exec "PRAGMA temp_store = MEMORY;"
  else
    conn.exec "PRAGMA query_only = ON;"

def openPool (path : System.FilePath) (opts : SqliteOptions := {}) : IO (Except DbError SqlitePool) := do
  try
    let isMemory := path.toString == ":memory:"
    if opts.readOnly && isMemory then return .error (.readOnly "no existing :memory: database")
    let writerMu ← if opts.readOnly then
      pure none
    else
      let w ← SQLite.openWith path SQLite.OpenFlags.readWriteCreate (busyTimeoutMs := opts.busyTimeoutMs)
      configureConn w false opts.busyTimeoutMs
      pure (some (← Std.Mutex.new w))
    -- For `:memory:` databases, readers must share the single writer connection!
    let rCount := if isMemory then 0 else max 1 opts.readerCount
    let readerCh ← Std.CloseableChannel.new (some (max 1 rCount))
    let mut readerConns : Array SQLite := #[]
    for _ in [:rCount] do
      let flags := if opts.readOnly then SQLite.OpenFlags.readonly else SQLite.OpenFlags.readWrite
      let r ← SQLite.openWith path flags (busyTimeoutMs := opts.busyTimeoutMs)
      configureConn r true opts.busyTimeoutMs
      readerConns := readerConns.push r
      discard <| EIO.toBaseIO (readerCh.sync.send r)
    return .ok {
      path,
      readOnly := opts.readOnly,
      writerMu,
      readerCh,
      readerConns,
      statsMu := ← Std.Mutex.new {},
      closedRef := ← IO.mkRef false
    }
  catch e =>
    return .error (.backend "sqlite.open" s!"sqlite open '{path}' failed: {e.toString}")

/-- Execute a read-only action on a pooled reader connection (or the writer for `:memory:`). -/
def withReader (pool : SqlitePool) (f : SQLite → IO (Except DbError α)) : IO (Except DbError α) := do
  if ← pool.closedRef.get then return .error .closed
  pool.statsMu.atomically (modify fun s => { s with readQueries := s.readQueries + 1 })
  if pool.readerConns.isEmpty then
    match pool.writerMu with
    | some mu => mu.atomically do
      let conn ← get
      f conn
    | none => return .error .closed
  else
    let some conn ← pool.readerCh.sync.recv
      | return .error .closed
    try
      f conn
    finally
      discard <| EIO.toBaseIO (pool.readerCh.sync.send conn)

/-- Execute a serialized write action on the single writer connection. -/
def withWriter (pool : SqlitePool) (f : SQLite → IO (Except DbError α)) : IO (Except DbError α) := do
  if ← pool.closedRef.get then return .error .closed
  if pool.readOnly then return .error (.readOnly "sqlite database opened read-only")
  let some mu := pool.writerMu | return .error (.readOnly "no sqlite writer connection")
  pool.statsMu.atomically (modify fun s => { s with writeTxs := s.writeTxs + 1 })
  mu.atomically do
    let conn ← get
    f conn

def bumpCommit (pool : SqlitePool) : IO Unit :=
  pool.statsMu.atomically (modify fun s => { s with commits := s.commits + 1 })

def stats (pool : SqlitePool) : IO DbStats :=
  pool.statsMu.atomically get

def close (pool : SqlitePool) : IO Unit := do
  pool.closedRef.set true
  discard <| EIO.toBaseIO pool.readerCh.close

end SqlitePool
end LeanDb.Sqlite
