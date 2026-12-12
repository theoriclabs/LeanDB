import SQLite
import LeanDb.Database
import LeanDb.Sqlite.Pool

/-! # `LeanDb.Sqlite.Backend` — Thin SQLite WAL Adapter (~95 LOC)

Adapts `SqlitePool` into the shared `Sql.SqlConn` / `SqlRunner` interface, runs `Sql.runSchemaGate`,
and exposes `Database.openSqlite`. Zero duplicated SQL planning or constraint logic.
-/

namespace LeanDb.Sqlite

open LeanDb LeanDb.Sql

private def bindAtom (stmt : SQLite.Stmt) (idx : Int32) : SqlAtom → IO Unit
  | .null => stmt.bindNull idx
  | .int64 i => stmt.bindInt64 idx i
  | .text s => stmt.bindText idx s
  | .blob bs => stmt.bindBlob idx bs

private def readAtom (stmt : SQLite.Stmt) (col : Int32) : IO SqlAtom := do
  match ← stmt.columnType col with
  | .null => return .null
  | .integer => return .int64 (← stmt.columnInt64 col)
  | .text => return .text (← stmt.columnText col)
  | .blob => return .blob (← stmt.columnBlob col)
  | .float =>
    let f ← stmt.columnDouble col
    return .text (Float64Bits.ofFloat f).toHex

private def classifySqliteErr (msg : String) : DbError :=
  if (msg.splitOn "UNIQUE constraint failed").length > 1 then
    .uniqueViolation { table := "", constraint := "unique", detail := msg }
  else if (msg.splitOn "FOREIGN KEY constraint failed").length > 1 then
    .foreignKeyViolation "" "" "" msg
  else .backend "sqlite" msg

private def mkSqlConn (conn : SQLite) : SqlConn where
  dialect := .sqlite
  queryRows sql params := do
    try
      let stmt ← conn.prepare sql
      for i in [:params.size] do
        bindAtom stmt (Int32.ofNat (i + 1)) params[i]!
      let mut out : Array (Array SqlAtom) := #[]
      while ← stmt.step do
        let nCols := stmt.columnCount
        let mut row : Array SqlAtom := Array.mkEmpty nCols.toNat
        for c in [:nCols.toNat] do
          row := row.push (← readAtom stmt (Int32.ofNat c))
        out := out.push row
      return .ok out
    catch e => return .error (classifySqliteErr e.toString)
  exec sql params := do
    try
      let stmt ← conn.prepare sql
      for i in [:params.size] do
        bindAtom stmt (Int32.ofNat (i + 1)) params[i]!
      while ← stmt.step do pure ()
      return .ok ()
    catch e => return .error (classifySqliteErr e.toString)
  execDdl sql := do
    try conn.exec sql; return .ok ()
    catch e => return .error (classifySqliteErr e.toString)

end LeanDb.Sqlite

namespace LeanDb.Database

open LeanDb.Sqlite LeanDb.Sql

/-- Open a SQLite-backed `Database S` (WAL mode, pooled concurrent readers, serialized writer, `PubSub`). -/
def openSqlite (S : Schema) (path : System.FilePath) (opts : SqliteOptions := {}) :
    IO (Except DbError (Database S)) := do
  let pool ← match ← SqlitePool.openPool path opts with
    | .ok p => pure p
    | .error e => return .error e

  -- Run shared `_leandb_meta` schema gate (refuses breaking diffs; applies additive DDL on writable)
  let gateRes ← if opts.readOnly then
    pool.withReader fun conn => runSchemaGate (mkSqlConn conn) S true
  else
    pool.withWriter fun conn => do
      try
        conn.beginTransaction .immediate
        match ← runSchemaGate (mkSqlConn conn) S false with
        | .ok () => conn.commit; return .ok ()
        | .error e => conn.rollback; return .error e
      catch e =>
        try conn.rollback catch _ => pure ()
        return .error (.backend "sqlite.schema" e.toString)
  match gateRes with
  | .error e => pool.close; return .error e
  | .ok () => pure ()

  -- Channel-based single-permit writer lease so `beginWrite` .. `finish` spans async calls safely
  let writerLease ← Std.CloseableChannel.new (some 1)
  if !opts.readOnly then
    if let some wMu := pool.writerMu then
      let wConn ← wMu.atomically get
      discard <| EIO.toBaseIO (writerLease.sync.send wConn)

  let runner : SqlRunner := {
    dialect := .sqlite
    readOnly := opts.readOnly
    acquireRead := do
      if ← pool.closedRef.get then return .error .closed
      pool.statsMu.atomically (modify fun s => { s with readQueries := s.readQueries + 1 })
      if pool.readerConns.isEmpty then
        let some conn ← writerLease.sync.recv | return .error .closed
        return .ok (mkSqlConn conn, discard <| EIO.toBaseIO (writerLease.sync.send conn))
      else
        let some conn ← pool.readerCh.sync.recv | return .error .closed
        return .ok (mkSqlConn conn, discard <| EIO.toBaseIO (pool.readerCh.sync.send conn))
    beginWrite := do
      if ← pool.closedRef.get then return .error .closed
      if opts.readOnly then return .error (.readOnly "sqlite")
      pool.statsMu.atomically (modify fun s => { s with writeTxs := s.writeTxs + 1 })
      let some conn ← writerLease.sync.recv | return .error .closed
      try conn.beginTransaction .immediate
      catch e =>
        discard <| EIO.toBaseIO (writerLease.sync.send conn)
        return .error (.backend "sqlite.begin" e.toString)
      let doneRef ← IO.mkRef false
      let finish : Option TableMask → IO (Except DbError Unit) := fun mask? => do
        if ← doneRef.get then return .ok ()
        doneRef.set true
        let res ← try
          if mask?.isSome then
            conn.commit
            pool.bumpCommit
            pure (.ok ())
          else
            conn.rollback
            pool.statsMu.atomically (modify fun s => { s with rollbacks := s.rollbacks + 1 })
            pure (.ok ())
        catch e =>
          try conn.rollback catch _ => pure ()
          pure (.error (.backend "sqlite.finish" e.toString))
        discard <| EIO.toBaseIO (writerLease.sync.send conn)
        return res
      return .ok (mkSqlConn conn, finish)
    stats := pool.stats
    close := do
      pool.close
      discard <| EIO.toBaseIO writerLease.close
  }
  return .ok {
    storage := .sql runner
    pubsub := ← PubSub.new
    schemaDefs := S.defs
    retired := ← IO.mkRef false
  }

end LeanDb.Database
