import TestsEngine.ChildTables

/-! Base descriptor (derived schema order, instance resolution); sessions over a
drifted instance; the `ensureColumns` race (#78) and backup suffixes. -/

open LeanDb

/-! ## Base descriptor: derived schema order and instance resolution -/

/-- Two entities whose derived table names collide: `UserProfile` and
    `userProfile` both become `user_profile` (`tableNameOf`). -/
structure UserProfile where
  n : String
  deriving Repr, LeanDb.Entity
structure userProfile where
  n : Nat
  deriving Repr, LeanDb.Entity

def testBaseSpecs : IO Unit := do
  -- an already-ordered list comes back unchanged, so fingerprints do not move
  check (orderSpecs schema == schema) "orderSpecs keeps a dependency-ordered list"
  -- a referrer listed before its target is moved after it; the rest stays stable
  let reversed := [Entity.spec Book, Entity.spec Author]
  check ((orderSpecs reversed).map (·.name) == ["author", "book"]) "orderSpecs orders FK target first"
  -- duplicates (a child table listed via its parent and on its own) collapse
  let dup := [Entity.spec Author, Entity.spec Book, Entity.spec Author]
  check ((orderSpecs dup).map (·.name) == ["author", "book"]) "orderSpecs dedups by name"
  -- Base.specs is the flattened, ordered table list
  let b : Base := { name := "t", tables := [CliTable.of Book, CliTable.of Author] }
  check (b.specs.map (·.name) == ["author", "book"]) "Base.specs derives the schema"
  check (fingerprint b.specs == fingerprint schema) "Base.specs fingerprint equals the hand-written schema"
  check (b.defaultInstance == ("data" / "t.sqlite")) "default instance path"
  -- `--db` only before the verb is consumed; after the verb it is argv
  match ← Instance.resolve b ["--db", "/tmp/x.sqlite", "rows", "book"] with
  | .ok (inst, args) =>
      check (inst.path == "/tmp/x.sqlite" && args == ["rows", "book"]) "--db before the verb resolves and strips"
      check (inst.backups == ("/tmp" / "backups")) "backups dir next to the instance"
  | .error m => throw <| IO.userError s!"FAIL: --db: {m}"
  match ← Instance.resolve b ["rows", "--db", "/tmp/x.sqlite", "book"] with
  | .ok (inst, args) =>
      check (args == ["rows", "--db", "/tmp/x.sqlite", "book"])
        "--db after the verb is not stripped"
      check (inst.path == b.defaultInstance) "a mid-argv --db does not choose the instance"
  | .error m => throw <| IO.userError s!"FAIL: mid-argv --db: {m}"
  match ← Instance.resolve b ["--db", "/tmp/x.sqlite", "--", "rows", "--db", "literal"] with
  | .ok (inst, args) =>
      check (inst.path == "/tmp/x.sqlite" && args == ["rows", "--db", "literal"])
        "-- ends options; a later --db is a positional argument"
  | .error m => throw <| IO.userError s!"FAIL: --db with --: {m}"
  match ← Instance.resolve b ["--db"] with
  | .ok _ => throw <| IO.userError "FAIL: --db without a path must be refused"
  | .error _ => pure ()
  -- a usage error must not create the instance file (#29)
  let usagePath : System.FilePath := ".lake" / "leandb_test_usage_nocreate.sqlite"
  if ← usagePath.pathExists then IO.FS.removeFile usagePath
  let code ← Cli.run b ["--db", usagePath.toString, "query", "missing"]
  check (code == 3) "unknown query is a usage error"
  check (!(← usagePath.pathExists)) "a usage error must not create the instance file"
  -- UserProfile and userProfile both derive table `user_profile` (#38)
  let collide : Base := { name := "c", tables := [CliTable.of UserProfile, CliTable.of userProfile] }
  match collide.check with
  | .error e =>
      check (e.code == "schema") "colliding table names are a schema error"
      check ((e.message.splitOn "user_profile").length > 1)
        s!"the collision names the table, got {e.message}"
  | .ok () => throw <| IO.userError "FAIL: UserProfile vs userProfile must be refused"

/-! ## Sessions: a drifted instance is served, gated, and admitted after migrate -/

private def sessDbPath : System.FilePath := ".lake" / "leandb_test_session.sqlite"

def testSession : IO Unit := do
  if ← sessDbPath.pathExists then IO.FS.removeFile sessDbPath
  let backups : System.FilePath := ".lake" / "backups"
  if ← backups.pathExists then IO.FS.removeDirAll backups
  -- an instance shaped by an older code: `author` had an extra nullable column
  let older : TableSpec := ⟨"author", #[col "name" .text, col "age" .integer,
    col "nick" .text (nullable := true)], #[], none⟩
  discard <| expectOk (← withDb sessDbPath [older] (pure ())) "create older"
  (← SQLite.open sessDbPath).exec "INSERT INTO author (name, age, nick) VALUES ('Ada', 36, 'A')"
  let b : Base := { name := "s", tables := [CliTable.of Author] }
  let inst := Instance.ofPath sessDbPath
  let sess ← expectOk (← Cli.Session.open b inst) "open a drifted instance"
  let code := fun (j : Lean.Json) => (j.getObjValAs? String "code").toOption.getD ""
  -- verbs are held back with the typed reason; version and migrate answer
  let r ← b.handle inst sess ["rows", "author"]
  check (code r == "schema_mismatch" && Cli.exitCodeOf r == 4) "drifted: rows is gated"
  let v ← b.handle inst sess ["version"]
  check ((v.getObjValAs? Bool "in_sync").toOption == some false) "drifted: version says out of sync"
  let st ← b.handle inst sess ["migrate", "status"]
  check ((st.getObjValAs? Bool "destructive").toOption == some true) "drifted: plan is destructive"
  let refused ← b.handle inst sess ["migrate", "apply"]
  check (code refused == "migrate" && Cli.exitCodeOf refused == 2) "destructive apply refused"
  check (code (← b.handle inst sess ["rows", "author"]) == "schema_mismatch") "still gated after refusal"
  let applied ← b.handle inst sess ["migrate", "apply", "--allow-destructive"]
  check ((applied.getObjValAs? Bool "ok").toOption == some true)
    s!"apply with the flag: {applied}"
  let rows ← b.handle inst sess ["rows", "author"]
  check ((rows.getObjValAs? Nat "count").toOption == some 1) "admitted after apply, data kept"
  let v ← b.handle inst sess ["version"]
  check ((v.getObjValAs? Bool "in_sync").toOption == some true
    && (v.getObjValAs? Nat "schema_version").toOption == some 2) "in sync at version 2"
  check (Cli.exitCodeOf (← b.handle inst sess ["frobnicate"]) == 3) "usage exit code"
  -- the apply took a full backup first; the journal names it
  let backup := (applied.getObjValAs? String "backup").toOption.getD ""
  check (backup.startsWith (System.FilePath.mk ".lake" / "backups" / "s-v1-").toString) s!"backup named by base/version: {backup}"
  check (← (System.FilePath.mk backup).pathExists) "backup file exists"
  check ((applied.getObjValAs? Nat "from_version").toOption == some 1
    && (applied.getObjValAs? Nat "to_version").toOption == some 2) "report carries the versions"
  let hist ← b.handle inst sess ["migrate", "history"]
  check ((hist.getObjValAs? Nat "count").toOption == some 1) "one journal row"
  -- rollback restores the pre-migration file: old shape, old version, gated again
  let rb ← b.handle inst sess ["migrate", "rollback"]
  check ((rb.getObjValAs? Bool "ok").toOption == some true
    && (rb.getObjValAs? Nat "schema_version").toOption == some 1
    && (rb.getObjValAs? Bool "in_sync").toOption == some false) s!"rollback restores v1: {rb}"
  check (code (← b.handle inst sess ["rows", "author"]) == "schema_mismatch") "gated again after rollback"
  let hist ← b.handle inst sess ["migrate", "history"]
  check ((hist.getObjValAs? Nat "count").toOption == some 1) "restored file journals the rollback"
  -- the `nick` column is back, with its data
  let dbr ← SQLite.open sessDbPath
  let st ← dbr.prepare "SELECT nick FROM author WHERE name = 'Ada'"
  discard <| st.step
  check ((← st.columnText 0) == "A") "rolled-back data intact"
  -- nothing else to roll back now; apply again without a backup
  check (code (← b.handle inst sess ["migrate", "rollback"]) == "migrate") "rollback refused without a backup"
  let again ← b.handle inst sess ["migrate", "apply", "--allow-destructive", "--no-backup"]
  check ((again.getObjValAs? Bool "ok").toOption == some true
    && (again.getObjValAs? String "backup").toOption.isNone) "--no-backup applies without one"
  check ((← b.handle inst sess ["rows", "author"] |>.map code) == "") "admitted after re-apply"
  -- explicit backup and restore
  let bk ← b.handle inst sess ["backup"]
  let bkPath := (bk.getObjValAs? String "backup").toOption.getD ""
  check (← (System.FilePath.mk bkPath).pathExists) "backup verb writes a file"
  check (code (← b.handle inst sess ["restore", ".lake/does-not-exist.sqlite"]) == "migrate") "restore refuses a missing file"
  let rs ← b.handle inst sess ["restore", bkPath]
  check ((rs.getObjValAs? Bool "in_sync").toOption == some true) "restore of a current backup stays in sync"
  check ((← b.handle inst sess ["rows", "author"] |>.map code) == "") "verbs admitted after restore"
  -- two backups in the same wall-second: the second gets a `-2` suffix
  -- (#74) instead of failing the verb
  let bk1 ← b.handle inst sess ["backup"]
  let bk2 ← b.handle inst sess ["backup"]
  let p1 := (bk1.getObjValAs? String "backup").toOption.getD ""
  let p2 := (bk2.getObjValAs? String "backup").toOption.getD ""
  check (p1 != p2) s!"two same-second backups get distinct paths: {p1} vs {p2}"
  check (p2.startsWith (System.FilePath.mk ".lake" / "backups" / "s-v2-").toString)
    s!"the second backup stays named by base/version: {p2}"
  check (← (System.FilePath.mk p2).pathExists) "the suffixed backup file exists"

/-- #78: two connections racing `ensureColumns` over the same file — the
    loser's `duplicate column name` must not fail its open. -/
private def ensureRaceDbPath : System.FilePath := ".lake" / "leandb_test_ensure_race.sqlite"

def testEnsureColumnsRace : IO Unit := do
  if ← ensureRaceDbPath.pathExists then IO.FS.removeFile ensureRaceDbPath
  let db ← SQLite.open ensureRaceDbPath
  db.exec "CREATE TABLE _leandb_migrations (idx INTEGER PRIMARY KEY)"
  let cols := [("from_version", "INTEGER"), ("to_version", "INTEGER")]
  -- the plain idempotence: a second connection's rescan sees the columns
  -- and skips every ALTER
  ensureColumns db "_leandb_migrations" cols
  let bConn ← SQLite.open ensureRaceDbPath
  ensureColumns bConn "_leandb_migrations" cols
  -- the loser's interleave (#78), deterministically: `ensureColumns`
  -- pre-scans `table_info` once and then ALTERs each requested column in
  -- turn, so a duplicated request entry replays exactly what two
  -- concurrent first upgrades do to the loser — its second ALTER runs on
  -- a stale pre-scan that no longer knows `note` exists, fails with
  -- `duplicate column name`, and the catch's re-check must treat
  -- present = success instead of refusing a fine database. (`extra`
  -- proves the ALTER after the tolerated duplicate still really runs.)
  db.exec "CREATE TABLE _leandb_probe (id INTEGER PRIMARY KEY)"
  ensureColumns db "_leandb_probe" [("note", "TEXT"), ("note", "TEXT"), ("extra", "INTEGER")]
  let stmt ← db.prepare
    "SELECT count(*) FROM pragma_table_info('_leandb_probe') WHERE name = 'note'"
  discard <| stmt.step
  check ((← stmt.columnInt64 0) == 1) "the column exists exactly once after the duplicate"

/-- #74: with the suggested backup path and its `-2` suffix both already
    taken, the next attempt is `<base>-3` — the suffix base is computed
    once from the suggested name, not recomputed from the last attempt
    (which would compound to `…-2-3`). -/
private def backupStemDbPath : System.FilePath := ".lake" / "leandb_test_backup_stem.sqlite"

def testBackupSuffixChain : IO Unit := do
  let dir : System.FilePath := ".lake" / "leandb_test_backup_stem"
  IO.FS.createDirAll dir
  let base := dir / "b-v1-0.sqlite"
  IO.FS.writeFile base "taken"
  IO.FS.writeFile (dir / "b-v1-0-2.sqlite") "taken"
  if ← backupStemDbPath.pathExists then IO.FS.removeFile backupStemDbPath
  -- an earlier run may have left a -3 behind: the chain must land on it
  if ← (dir / "b-v1-0-3.sqlite").pathExists then IO.FS.removeFile (dir / "b-v1-0-3.sqlite")
  let conn ← expectOk (← openDbRaw backupStemDbPath) "open the stem probe"
  let dest ← backupToUniquified conn base
  check (dest.toString.endsWith "b-v1-0-3.sqlite")
    s!"the third collision is -3, not a compounded suffix: {dest}"
  check (← dest.pathExists) "the -3 backup file was written"
