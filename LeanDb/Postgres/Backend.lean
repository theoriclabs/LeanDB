import LeanDb.Database
import LeanDb.Postgres.Pool
import LeanDb.Postgres.Listener

/-! # `LeanDb.Postgres.Backend` — Thin Native PostgreSQL v3 Adapter (~120 LOC)

Adapts `LeanDb.Postgres.Pool` + `CommitListener` (`LISTEN/NOTIFY`) into the shared
`Sql.SqlConn` / `SqlRunner` interface, runs `Sql.runSchemaGate`, and exposes `Database.openPostgres`.
Zero duplicated SQL planning or constraint logic.
-/

namespace LeanDb.Postgres

open LeanDb LeanDb.Sql

structure PostgresOptions where
  maxConnections : Nat := 10
  minIdle        : Nat := 1
  readOnly       : Bool := false
  enableListener : Bool := true
  notifyChannel  : String := "leandb_commits"
  deriving Repr, BEq, Inhabited

private def mkPgSqlConn (conn : Conn) : SqlConn where
  dialect := .postgres
  queryRows sql params := do
    let pgParams := params.map ToPgParam.toPgParam
    match ← conn.query sql pgParams with
    | .error e => return .error e.toDbError
    | .ok rows =>
      let mut out : Array (Array SqlAtom) := Array.mkEmpty rows.size
      for r in rows do
        match r.toSqlAtoms with
        | .error e => return .error e.toDbError
        | .ok atoms => out := out.push atoms
      return .ok out
  exec sql params := do
    let pgParams := params.map ToPgParam.toPgParam
    match ← conn.query sql pgParams with
    | .error e => return .error e.toDbError
    | .ok _ => return .ok ()
  execDdl sql := do
    match ← conn.execSimple sql with
    | .error e => return .error e.toDbError
    | .ok _ => return .ok ()

end LeanDb.Postgres

namespace LeanDb.Database

open LeanDb.Postgres LeanDb.Sql

/-- Open a native PostgreSQL-backed `Database S` (`JSONB`, `COLLATE "C"`, `LISTEN/NOTIFY`). -/
def openPostgres (S : Schema) (url : String) (opts : PostgresOptions := {}) :
    IO (Except DbError (Database S)) := do
  let pool ← match ← Pool.newFromUrl url opts.maxConnections opts.minIdle with
    | .ok p => pure p
    | .error e => return .error e.toDbError

  -- Run shared `_leandb_meta` schema gate inside a transaction on writable connections
  let gateRes : Except DbError Unit ← do
    match ← pool.acquire with
    | .error e => pure (.error e.toDbError)
    | .ok conn =>
      try
        if opts.readOnly then
          runSchemaGate (mkPgSqlConn conn) S true
        else
          match ← conn.execSimple "BEGIN" with
          | .error e => pure (.error e.toDbError)
          | .ok _ =>
            match ← runSchemaGate (mkPgSqlConn conn) S false with
            | .ok () =>
              match ← conn.execSimple "COMMIT" with
              | .ok _ => pure (.ok ())
              | .error e => pure (.error e.toDbError)
            | .error e =>
              discard <| conn.execSimple "ROLLBACK"
              pure (.error e)
      finally
        pool.release conn

  match gateRes with
  | .error e => pool.close; return .error e
  | .ok () => pure ()

  let ps ← PubSub.new
  let listener? ← if opts.enableListener then
    match ← CommitListener.start pool ps opts.notifyChannel with
    | .ok l => pure (some l)
    | .error e => pool.close; return .error e.toDbError
  else pure none

  let notifyChan := pool.config.scopedChannel opts.notifyChannel
  let statsMu ← Std.Mutex.new ({} : DbStats)
  let closedRef ← IO.mkRef false

  let runner : SqlRunner := {
    dialect := .postgres
    readOnly := opts.readOnly
    acquireRead := do
      if ← closedRef.get then return .error .closed
      statsMu.atomically (modify fun s => { s with readQueries := s.readQueries + 1 })
      match ← pool.acquire with
      | .error e => return .error e.toDbError
      | .ok conn => return .ok (mkPgSqlConn conn, pool.release conn)
    beginWrite := do
      if ← closedRef.get then return .error .closed
      if opts.readOnly then return .error (.readOnly "postgres")
      statsMu.atomically (modify fun s => { s with writeTxs := s.writeTxs + 1 })
      let conn ← match ← pool.acquire with
        | .error e => return .error e.toDbError
        | .ok c => pure c
      match ← conn.execSimple "BEGIN ISOLATION LEVEL SERIALIZABLE" with
      | .error e => pool.release conn; return .error e.toDbError
      | .ok _ => pure ()
      let doneRef ← IO.mkRef false
      let finish : Option TableMask → IO (Except DbError Unit) := fun mask? => do
        if ← doneRef.get then return .ok ()
        doneRef.set true
        let res ← match mask? with
          | some mask =>
            if !mask.isEmpty then
              let payload := if mask.isAll then String.intercalate "," S.tableNames.toList
                             else String.intercalate "," mask.names.toList
              if let .error e ← conn.query "SELECT pg_notify($1, $2)" #[PgParam.text notifyChan, PgParam.text payload] then
                discard <| conn.execSimple "ROLLBACK"
                statsMu.atomically (modify fun s => { s with rollbacks := s.rollbacks + 1 })
                pool.release conn
                return .error e.toDbError
            match ← conn.execSimple "COMMIT" with
            | .ok _ =>
              statsMu.atomically (modify fun s => { s with commits := s.commits + 1 })
              pure (.ok ())
            | .error e => pure (.error e.toDbError)
          | none =>
            discard <| conn.execSimple "ROLLBACK"
            statsMu.atomically (modify fun s => { s with rollbacks := s.rollbacks + 1 })
            pure (.ok ())
        pool.release conn
        return res
      return .ok (mkPgSqlConn conn, finish)
    stats := statsMu.atomically get
    close := do
      closedRef.set true
      if let some l := listener? then l.close
      pool.close
  }
  return .ok {
    storage := .sql runner
    pubsub := ps
    schemaDefs := S.defs
    retired := ← IO.mkRef false
  }

end LeanDb.Database
