import LeanDb.Derive
import LeanDb.Postgres.Migrate

namespace TestsPostgres.Migrations

open LeanDb hiding Conn
open LeanDb.Postgres (Conn PgM)

structure Payload where
  labels : List String
  deriving LeanDb.DbJson

instance : ColCodec Payload := ColCodec.json Payload

namespace V1
inductive State where
  | queued | running
  deriving LeanDb.ClosedEnum

structure Ticket where
  subject : String
  state : State
  payload : Payload
  deriving LeanDb.Entity
end V1

namespace V2
inductive State where
  | queued | running | complete
  deriving LeanDb.ClosedEnum

structure Ticket where
  subject : String
  state : State
  payload : Payload
  kind : String
  comment : Option String
  priority : Int64 := 5
  deriving LeanDb.Entity

migration% fillKind := Ticket.addField kind (fill := "batch's \\ import")
end V2

namespace V3
structure Ticket where
  subject : String
  state : V2.State
  payload : Payload
  kind : String
  comment : Option String
  priority : String
  deriving LeanDb.Entity
end V3

private def ticketIndex (predicate : String) : IndexSpec :=
  { unique := true, name := some "ticket_subject_unique", columns := #["subject"],
    collate := some .nocase, partialWhere := some predicate }

private def references : List TableSpec :=
  let ref (name : String) (optional : Bool) (cascade : Bool) : ColumnSpec :=
    { name, sqlType := .integer, nullable := optional, fkTable := some name, cascade }
  [{ name := "parent", columns := #[ref "child" true false] },
   { name := "child", columns := #[ref "parent" false true] }]

private def nullableKeys (unique : Bool) : TableSpec :=
  { name := "nullable_key"
    columns := #[{ name := "key", sqlType := .text, nullable := true, fkTable := none }]
    indexes := if unique then #[{ unique := true, columns := #["key"] }] else #[] }

private def v1 : List TableSpec :=
  Entity.spec V1.Ticket :: references ++ [nullableKeys false]

private def v2 : List TableSpec :=
  { Entity.spec V2.Ticket with indexes := #[ticketIndex "priority = 5"] } :: references ++ [nullableKeys true]

private def v3 : List TableSpec :=
  [{ name := "metrics", columns := #[] },
    { Entity.spec V3.Ticket with indexes := #[ticketIndex "priority = 'rank:5'"] }] ++ references ++ [nullableKeys true]

private def transform (fail : Bool) : LeanDb.Migration := {
  fromFingerprint := LeanDb.fingerprint v2
  toFingerprint := LeanDb.fingerprint v3
  snapshot := v3
  steps := [LeanDb.Step.transformT V2.Ticket V3.Ticket fun old =>
    if fail then throw "transform refused this row"
    else pure ⟨old.subject, old.state, old.payload, old.kind, old.comment, s!"rank:{old.priority}"⟩] }

private def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def both (a b : Conn) (action : PgM α) : IO (α × α) := do
  let start ← IO.mkRef false
  let worker (conn : Conn) := do
    while !(← start.get) do IO.sleep 1
    PgM.run conn action
  let first ← IO.asTask (worker a)
  let second ← IO.asTask (worker b)
  start.set true
  let x ← IO.ofExcept first.get
  let y ← IO.ofExcept second.get
  return (← IO.ofExcept x, ← IO.ofExcept y)

private def runM (conn : Conn) (action : PgM α) : IO α := do
  IO.ofExcept (← PgM.run conn action)

private def exec (conn : Conn) (sql : String) : IO Unit :=
  runM conn (LeanDb.Postgres.execUnit sql)

private def field (conn : Conn) (sql : String) [LeanDb.Postgres.FromPgValue α] : IO α := do
  let some row ← runM conn (LeanDb.Postgres.queryOne? sql)
    | throw (IO.userError s!"query returned no rows: {sql}")
  IO.ofExcept (row.getAs 0)

private def seed (conn : Conn) : IO String := do
  let canonical := (Lean.toJson (Payload.mk ["a", "\x00", "β"])).compress
  runM conn <| LeanDb.Postgres.execUnit
    "INSERT INTO ticket(subject, state, payload) VALUES ('Batch', 'queued', $1), ('BATCH', 'running', $1)"
    #[.text canonical]
  exec conn "INSERT INTO nullable_key(key) VALUES (NULL), (NULL)"
  exec conn "INSERT INTO parent DEFAULT VALUES"
  exec conn "INSERT INTO child(parent) VALUES (1)"
  let result ← conn.execUnit "UPDATE parent SET child = 99"
  match result with
  | .error e =>
      expect (e.fkConstraint? == some (LeanDb.Postgres.Schema.fkName "parent" "child"))
        "wrong FK diagnostic"
  | .ok _ => throw (IO.userError "invalid FK unexpectedly accepted")
  exec conn "DELETE FROM parent"
  expect ((← field (α := Int64) conn "SELECT count(*) FROM child") == 0) "FK cascade did not run"
  return canonical

private def verifyFresh (a b : Conn) (schema : String) : IO Unit := do
  exec a "CREATE TABLE unmanaged (id BIGINT)"
  let unmanaged ← runM a (LeanDb.Postgres.Gate.check { specs := v1 })
  expect (match unmanaged with | .refused [.unsupported "unmanaged" _] => true | _ => false)
    "dry run should flag a namespace with foreign tables"
  let rejected ← a.verify v1
  expect (rejected matches .error _) "startup would stamp an unmanaged schema"
  exec a "DROP TABLE unmanaged"
  let first ← both a b (LeanDb.Postgres.Gate.apply { specs := v1 })
  expect (match first with | (.fresh, .upToDate) | (.upToDate, .fresh) => true | _ => false)
    "concurrent startup should create one schema"
  let snapshot ← runM a (LeanDb.Postgres.Schema.readSnapshot schema)
  expect (snapshot.any fun s => s.fingerprint == LeanDb.fingerprint v1 &&
    s.specs == v1 && s.version == 1) "stored schema metadata differs from the compiled schema"
  expect (← runM a (LeanDb.Postgres.Schema.relationExists schema (LeanDb.Postgres.Schema.fkIndexName "parent" "child")))
    "missing foreign key index"
  exec a "ALTER TABLE ticket RENAME TO wrong_table"
  let drift ← a.verify v1
  expect (drift matches .error _) "the original fingerprint should not hide a renamed table"
  exec a "ALTER TABLE wrong_table RENAME TO ticket"

private def applyAdditive (a b : Conn) (canonical : String) : IO Unit := do
  let target : LeanDb.Gate.Target := { specs := v2 }
  let missing ← runM a (LeanDb.Postgres.Gate.check target)
  expect (match missing with | .refused [.missingFill _ "ticket" "kind"] => true | _ => false)
    "required field without a fill should refuse"
  let duplicate ← runM a (LeanDb.Postgres.Gate.check target [V2.fillKind])
  expect (match duplicate with
    | .refused [.duplicates _ "ticket" "ticket_subject_unique" _ [subjects],
                .duplicates _ "nullable_key" "uq_nullable_key_key" _ [nulls]] =>
        subjects.rows == [1, 2] && nulls.rows == [1, 2] && nulls.key == [("key", .null)]
    | _ => false) "unique preflight missed existing case-folded or NULL duplicates"
  let rejected ← PgM.run a (LeanDb.Postgres.Gate.apply target [V2.fillKind])
  expect (rejected matches .error _) "duplicate-containing migration should fail"
  IO.ofExcept (← a.verify v1)
  exec a "DELETE FROM ticket WHERE id = 2"
  exec a "DELETE FROM nullable_key WHERE id = 2"
  let results ← both a b (LeanDb.Postgres.Gate.apply target [V2.fillKind])
  expect (match results with | (.applied .., .upToDate) | (.upToDate, .applied ..) => true | _ => false)
    "concurrent gate callers failed to serialize the additive migration"
  expect ((← runM a LeanDb.Postgres.Gate.appliedMigrations) == [V2.fillKind.name])
    "typed fill should be recorded once"
  expect ((← field (α := String) a "SELECT kind FROM ticket") == "batch's \\ import")
    "the fill did not survive PostgreSQL quoting"
  expect ((← field (α := Int64) a "SELECT priority FROM ticket") == 5)
    "the new default did not backfill"
  expect ((← field (α := Option String) a "SELECT comment FROM ticket") == none)
    "the optional field should be NULL"
  expect ((← field (α := String) a "SELECT payload FROM ticket") == canonical)
    "canonical JSON text changed during the migration"
  exec a "UPDATE ticket SET state = 'complete'"
  let collision ← a.execUnit "INSERT INTO ticket(subject, state, payload, kind) VALUES ('batch', 'queued', '{}', 'x')"
  expect (match collision with | .error e => e.uniqueConstraint? == some "ticket_subject_unique" | .ok _ => false)
    "unique index should report its physical name"
  let nullCollision ← a.execUnit "INSERT INTO nullable_key DEFAULT VALUES"
  expect (match nullCollision with | .error e => e.uniqueConstraint? == some "uq_nullable_key_key" | .ok _ => false)
    "unique index should treat existing and inserted NULL keys as equal"

private def applyVersioned (conn : Conn) (schema : String) : IO Unit := do
  let rejected ← PgM.run conn (LeanDb.Postgres.Migration.apply (transform true) 3)
  expect (match rejected with | .error (.decode _ "transform refused this row") => true | _ => false)
    "a failed transform should give its row diagnostic"
  expect (!(← runM conn (LeanDb.Postgres.Schema.relationExists schema "metrics")))
    "failed transform left DDL behind"
  IO.ofExcept (← conn.verify v2)
  let report ← runM conn (LeanDb.Postgres.Migration.apply (transform false) 3)
  expect (report.fromVersion == some 2 && report.toVersion == some 3)
    "migration report has the wrong versions"
  IO.ofExcept (← conn.verify v3)
  expect ((← field (α := String) conn "SELECT priority FROM ticket WHERE id = 1") == "rank:5")
    "typed transform failed to preserve the original id or map the value"
  let id ← field (α := Int64) conn
    "INSERT INTO ticket(subject, state, payload, kind, priority) VALUES ('other', 'queued', '{}', 'x', 'none') RETURNING id"
  expect (id > 2) "typed migration restarted the identity sequence"
  exec conn "DROP INDEX uq_nullable_key_key"
  let drift ← conn.verify v3
  expect (drift matches .error _) "the original fingerprint should not hide a missing unique index"

def runLive (url : String) : IO Unit := do
  let schema := s!"leandb_migrations_{← IO.monoNanosNow}"
  let a ← IO.ofExcept (← Conn.connectUrl url)
  try
    exec a s!"CREATE SCHEMA {quoteIdent schema}"
    try
      exec a s!"SET search_path TO {quoteIdent schema}"
      let b ← IO.ofExcept (← Conn.connectUrl url)
      try
        exec b s!"SET search_path TO {quoteIdent schema}"
        verifyFresh a b schema
        let canonical ← seed a
        applyAdditive a b canonical
        applyVersioned a schema
      finally
        b.close
    finally
      exec a s!"DROP SCHEMA {quoteIdent schema} CASCADE"
  finally
    a.close
  IO.println "PostgreSQL schema gate: concurrent startup, additive and versioned migrations PASS"

end TestsPostgres.Migrations
