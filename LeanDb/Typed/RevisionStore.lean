import LeanDb.Transaction

/-! Internal SQLite revision registry. It lives in the same database and transaction
as the model rows. Databases from earlier releases start with revision zero. -/

namespace LeanDb.RevisionStore

private def tableExists (db : SQLite) : IO Bool := do
  let stmt ← db.prepare
    "SELECT 1 FROM main.sqlite_schema WHERE type = 'table' AND name = '_leandb_entity_revisions'"
  stmt.step

private def readRevision (stmt : SQLite.Stmt) (column : Int32) : IO Nat := do
  unless (← stmt.columnType column) == .integer do
    throw (IO.userError "invalid LeanDB entity revision storage type")
  let revision ← stmt.columnInt64 column
  unless revision > 0 do throw (IO.userError "invalid LeanDB entity revision")
  return revision.toNatClampNeg

def get (entity : String) : DbM Nat := untrackedSqlite fun db => do
  unless ← tableExists db do return 0
  let stmt ← db.prepare "SELECT revision FROM main._leandb_entity_revisions WHERE entity = ?1"
  stmt.bindText 1 entity
  if ← stmt.step then readRevision stmt 0 else pure 0

def load : DbM (List (String × Nat)) := untrackedSqlite fun db => do
  unless ← tableExists db do return []
  let stmt ← db.prepare "SELECT entity, revision FROM main._leandb_entity_revisions ORDER BY entity"
  let mut revisions := []
  while ← stmt.step do
    revisions := (← stmt.columnText 0, ← readRevision stmt 1) :: revisions
  return revisions.reverse

def bump (entity : String) : DbM Nat := untrackedSqlite fun db => do
  db.exec "CREATE TABLE IF NOT EXISTS main._leandb_entity_revisions (\
    entity TEXT PRIMARY KEY NOT NULL, \
    revision INTEGER NOT NULL CHECK (typeof(revision) = 'integer' AND revision > 0))"
  let stmt ← db.prepare "INSERT INTO main._leandb_entity_revisions (entity, revision) VALUES (?1, 1) \
    ON CONFLICT (entity) DO UPDATE SET revision = revision + 1 RETURNING revision"
  stmt.bindText 1 entity
  unless ← stmt.step do throw (IO.userError "missing LeanDB entity revision")
  let revision ← readRevision stmt 0
  discard <| stmt.step
  return revision

end LeanDb.RevisionStore
