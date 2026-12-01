import TestsEngine.Sessions

/-! Restore safety: a bad source is refused before the instance is touched; WAL
sources, resilience, and the verb error boundary (#73). -/

open LeanDb

/-! ## Restore safety: a bad source is refused before the instance is touched

Issue #25: `restore` used to overwrite the instance before validating the
source, destroying user data on failure and leaving the session silently
serving an empty in-memory database. -/

structure Probe where
  label : String
  deriving Repr, LeanDb.Entity

def restoreDbPath : System.FilePath := ".lake" / "leandb_test_restore.sqlite"

def testRestoreSafety : IO Unit := do
  if ← restoreDbPath.pathExists then IO.FS.removeFile restoreDbPath
  let garbage : System.FilePath := ".lake" / "leandb_test_restore_garbage.txt"
  IO.FS.writeFile garbage "dear instance, I am not a database"
  let dir : System.FilePath := ".lake" / "leandb_test_restore_dir"
  unless ← dir.pathExists do IO.FS.createDir dir
  -- the magic check, pure: text, a truncated header, the real magic
  check (!Restore.headerOk "definitely not sqlite".toUTF8) "magic check rejects text"
  check (!Restore.headerOk "SQLite format 3".toUTF8) "magic check rejects a truncated header"
  check (Restore.headerOk Restore.magic) "magic check accepts the magic"
  discard <| expectOk (← withDb restoreDbPath [Entity.spec Probe] (pure ()))
    "create the restore probe"
  let head ← IO.FS.readBinFile restoreDbPath
  check (Restore.headerOk (head.extract 0 16)) "a real instance carries the magic header"
  let b : Base := { name := "r", tables := [CliTable.of Probe] }
  let inst := Instance.ofPath restoreDbPath
  let sess ← expectOk (← Cli.Session.open b inst) "open the probe"
  discard <| b.handle inst sess ["insert", "probe", "{\"label\":\"keep\"}"]
  let before ← IO.FS.readBinFile restoreDbPath
  -- a garbage source: refused with a typed error, the live session and
  -- the instance file untouched
  let refused ← b.handle inst sess ["restore", garbage.toString]
  check ((refused.getObjValAs? Bool "ok").toOption == some false) s!"garbage restore refused: {refused}"
  check ((refused.getObjValAs? String "code").toOption == some "migrate")
    s!"garbage restore is a typed migrate error: {refused}"
  let rows ← b.handle inst sess ["rows", "probe"]
  check ((rows.getObjValAs? Nat "count").toOption == some 1) s!"session still serves the live data: {rows}"
  check ((← IO.FS.readBinFile restoreDbPath) == before) "garbage restore left the instance file untouched"
  -- a directory as source: refused the same way
  let refusedDir ← b.handle inst sess ["restore", dir.toString]
  check ((refusedDir.getObjValAs? Bool "ok").toOption == some false)
    s!"directory restore refused: {refusedDir}"
  let rowsDir ← b.handle inst sess ["rows", "probe"]
  check ((rowsDir.getObjValAs? Nat "count").toOption == some 1)
    "session still serves the live data after a directory source"
  check ((← IO.FS.readBinFile restoreDbPath) == before) "directory restore left the instance file untouched"
  -- the happy path is unchanged: backup, insert more, restore back
  let bk ← b.handle inst sess ["backup"]
  let bkPath := (bk.getObjValAs? String "backup").toOption.getD ""
  discard <| b.handle inst sess ["insert", "probe", "{\"label\":\"extra\"}"]
  let rs ← b.handle inst sess ["restore", bkPath]
  check ((rs.getObjValAs? Bool "ok").toOption == some true) s!"restore of a valid backup succeeds: {rs}"
  let rows ← b.handle inst sess ["rows", "probe"]
  check ((rows.getObjValAs? Nat "count").toOption == some 1) "the restored instance holds the backup's rows"

private def resilienceDbPath : System.FilePath := ".lake" / "leandb_test_restore_resilience.sqlite"

/-- #60: committed WAL frames must survive restore, while the source's
    uncommitted transaction must stay out of the restored snapshot. -/
def testRestoreWalSource : IO Unit := do
  let src : System.FilePath := ".lake" / "leandb_test_restore_wal_source.sqlite"
  let dest : System.FilePath := ".lake" / "leandb_test_restore_wal_dest.sqlite"
  for path in [src, dest] do
    if ← path.pathExists then IO.FS.removeFile path
  let source ← expectOk (← openDb src [Entity.spec Probe]) "open WAL restore source"
  source.raw.exec "PRAGMA wal_autocheckpoint = 0"
  source.raw.exec "PRAGMA wal_checkpoint(TRUNCATE)"
  discard <| expectOk (← (insert Probe ⟨"committed in WAL"⟩).run source) "commit after checkpoint"
  let wal : System.FilePath := src.toString ++ "-wal"
  check ((← wal.metadata).byteSize > 0) "source has committed WAL frames"
  discard <| expectOk (← withDb dest [Entity.spec Probe] do
    discard <| insert Probe ⟨"replace this"⟩) "create WAL restore destination"
  source.raw.exec "BEGIN IMMEDIATE"
  source.raw.exec "INSERT INTO probe (label) VALUES ('uncommitted')"
  try
    discard <| expectOk (← Restore.swapFile dest src) "restore a live WAL source"
    let rows ← expectOk (← withDb dest [Entity.spec Probe] (fetchAll Probe)) "read WAL restore"
    check (rows.map (·.val.label) == #["committed in WAL"])
      "restore includes committed WAL data and excludes uncommitted writes"
    let pending ← source.raw.prepare "SELECT COUNT(*) FROM probe"
    discard <| pending.step
    check ((← pending.columnInt64 0) == 2) "restore leaves the source transaction intact"
  finally
    source.raw.exec "ROLLBACK"

/-- #59/#77: restore failure paths leave the session consistent. The
    transient case (first reopen fails, retry succeeds) cannot be forced
    deterministically, so the gate recompute is proven on the reachable
    paths: an early failure touches neither gate nor dead flag, and a
    successful swap always re-derives the gate from the connection that
    was actually installed. The deterministic stand-in for a reopen that
    fails twice is a valid SQLite source whose `_leandb_log` is a VIEW:
    validation (magic + quick_check) passes, the swap happens, and both
    `openDbRaw` attempts then fail on the `CREATE TABLE IF NOT EXISTS`. -/
def testRestoreResilience : IO Unit := do
  if ← resilienceDbPath.pathExists then IO.FS.removeFile resilienceDbPath
  let poison : System.FilePath := ".lake" / "leandb_test_restore_poison.sqlite"
  if ← poison.pathExists then IO.FS.removeFile poison
  let garbage : System.FilePath := ".lake" / "leandb_test_restore_res_garbage.txt"
  IO.FS.writeFile garbage "dear instance, I am not a database"
  let other : System.FilePath := ".lake" / "leandb_test_restore_other.sqlite"
  if ← other.pathExists then IO.FS.removeFile other
  let b : Base := { name := "rr", tables := [CliTable.of Probe] }
  let inst := Instance.ofPath resilienceDbPath
  discard <| expectOk (← withDb resilienceDbPath [Entity.spec Probe] (pure ())) "create the live instance"
  let sess ← expectOk (← Cli.Session.open b inst) "open the live instance"
  discard <| b.handle inst sess ["insert", "probe", "{\"label\":\"live\"}"]
  let bk ← b.handle inst sess ["backup"]
  let bkPath := (bk.getObjValAs? String "backup").toOption.getD ""
  let code := fun (j : Lean.Json) => (j.getObjValAs? String "code").toOption.getD ""
  -- an early failure (no swap) poisons nothing: the gate and the dead
  -- flag stay as they were, and the session still serves its data
  let refused ← b.handle inst sess ["restore", garbage.toString]
  check (code refused == "migrate") s!"garbage source refused: {refused}"
  check ((← sess.gate.get).isNone && (← sess.dead.get).isNone) "an early failure poisons nothing"
  let rows ← b.handle inst sess ["rows", "probe"]
  check ((rows.getObjValAs? Nat "count").toOption == some 1) "session still serves the live data"
  -- a successful swap re-derives the gate from the installed connection:
  -- a foreign-schema file restores, but the session is gated for drift
  discard <| expectOk (← withDb other [Entity.spec Author] (pure ())) "create a foreign-schema source"
  let drifted ← b.handle inst sess ["restore", other.toString]
  check ((drifted.getObjValAs? Bool "ok").toOption == some true) s!"restore of the foreign file succeeds: {drifted}"
  check ((drifted.getObjValAs? Bool "in_sync").toOption == some false) "the recomputed gate says out of sync"
  let rows ← b.handle inst sess ["rows", "probe"]
  check (code rows == "schema_mismatch") "the session is gated by the recomputed gate"
  let back ← b.handle inst sess ["restore", bkPath]
  check ((back.getObjValAs? Bool "ok").toOption == some true
    && (back.getObjValAs? Bool "in_sync").toOption == some true) s!"restore back: {back}"
  -- the reopen that fails twice: the poison source swaps in, then both
  -- `openDbRaw` attempts fail — the gate is set, and the dead flag marks
  -- the session as serving the old unlinked inode
  let pdb ← SQLite.open poison
  pdb.exec "CREATE TABLE filler (x INTEGER)"
  pdb.exec "CREATE VIEW _leandb_log AS SELECT 1"
  let dead ← b.handle inst sess ["restore", poison.toString]
  check ((dead.getObjValAs? Bool "ok").toOption == some false
    && code dead == "sqlite") s!"post-swap reopen failure reported: {dead}"
  check ((← sess.dead.get).isSome) "both reopens failing sets the dead flag"
  check (code (← b.handle inst sess ["version"]) == "sqlite") "version refuses on a dead session (#77)"
  check (code (← b.handle inst sess ["backup"]) == "sqlite") "backup refuses on a dead session"
  check (code (← b.handle inst sess ["migrate", "status"]) == "sqlite") "migrate refuses on a dead session"
  let gated ← b.handle inst sess ["rows", "probe"]
  check (code gated == "sqlite") "gated verbs answer the gate error"

private def boundaryDbPath : System.FilePath := ".lake" / "leandb_test_boundary.sqlite"

/-- #73: a raw IO exception inside a verb comes back as `ok:false` JSON —
    one bad query must not kill the serve/MCP loops or drop the HTTP
    response. Dropping the journal table under the session's feet (via a
    second connection) makes `migrate history`'s raw `conn.raw.prepare`
    throw "no such table". -/
def testHandleBoundary : IO Unit := do
  if ← boundaryDbPath.pathExists then IO.FS.removeFile boundaryDbPath
  let b : Base := { name := "xb", tables := [CliTable.of Probe] }
  discard <| expectOk (← withDb boundaryDbPath [Entity.spec Probe] (pure ())) "create the boundary instance"
  let inst := Instance.ofPath boundaryDbPath
  let sess ← expectOk (← Cli.Session.open b inst) "open"
  let v ← b.handle inst sess ["version"]
  check ((v.getObjValAs? Bool "ok").toOption == some true) "normal verbs answer"
  (← SQLite.open boundaryDbPath).exec "DROP TABLE _leandb_migrations"
  -- must not throw: the boundary catch turns the raw error into JSON
  let r ← b.handle inst sess ["migrate", "history"]
  check ((r.getObjValAs? Bool "ok").toOption == some false
    && (r.getObjValAs? String "code").toOption == some "sqlite")
    s!"an escaped IO error comes back as ok:false JSON: {r}"
  let v2 ← b.handle inst sess ["version"]
  check ((v2.getObjValAs? Bool "ok").toOption == some true) "the session keeps serving after the caught failure"
