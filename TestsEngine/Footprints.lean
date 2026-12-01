import TestsEngine.Chains
import TestsLdb24

/-! Footprints: what a query reads, statically; `ExtRef`; the log as data;
impact; log retention policy. -/

open LeanDb

/-! ## Footprints: what a query reads, statically; the log as data; impact -/

/-- Cross-database nominal reference: stored as `INTEGER` with no local FK constraint. -/
structure ExtNote where
  target : ExtRef Author
  label : String
  deriving Repr, LeanDb.Entity

-- Nominal safety: `ExtRef Book` cannot satisfy `ExtRef Author`.
#check_failure (⟨(⟨1⟩ : ExtRef Book), "x"⟩ : ExtNote)

def notesForExtAuthor (author : ExtRef Author) : DbM (Array (Stored ExtNote)) :=
  select [ExtNote] (fun n => n.val.target == author) (.key (·.val.label))

def importedNotesWrapper (needle : String) : DbM (Array (Stored TestsLdb24.Note)) :=
  TestsLdb24.notesMatching needle

private def extDbPath : System.FilePath := ".lake" / "leandb_test_extref.sqlite"

def testExtRefAndCrossPkgFootprint : IO Unit := do
  -- Schema: ExtRef is INTEGER NOT NULL with fkTable = none and no REFERENCES clause.
  let cols := Entity.columns ExtNote
  check ((cols.getD 0 default).fkTable == none) "ExtRef column has no local fkTable"
  let ddl := (Entity.spec ExtNote).ddl
  check ((ddl.splitOn "REFERENCES").length == 1) s!"ExtRef DDL must omit REFERENCES, got {ddl}"
  -- validateSchema passes even though Author is absent from this base's tables.
  let _ ← expectOk (validateSchema [Entity.spec ExtNote]) "validateSchema accepts ExtRef without target table"
  -- Cross-module/package queryFootprint picks up helper plans from TestsLdb24.
  let qImported : QueryEntry := query% importedNotesWrapper
  check (qImported.footprint.columns.contains ("TestsLdb24.Note", "text"))
    s!"cross-module queryFootprint missing TestsLdb24.Note.text: {qImported.footprint.columns}"
  -- Storage + ExtRef/Id conversions + CLI arg/render + equality predicate.
  let aId : LeanDb.Id Author := ⟨42⟩
  let aExt : ExtRef Author := aId.extRef
  check (aExt.id == aId && aExt.positive && aExt.toNat == 42) "ExtRef/Id conversion helpers"
  check (LeanDb.CliRender.render aExt == "42") "CliRender ExtRef"
  check ((LeanDb.Cli.CliArg.parse "42" : Except String (ExtRef Author)).toOption == some aExt) "CliArg ExtRef"
  if ← extDbPath.pathExists then IO.FS.removeFile extDbPath
  let b : Base := { name := "ext", tables := [CliTable.of ExtNote], queries := [query% notesForExtAuthor] }
  let inst := Instance.ofPath extDbPath
  let sess ← expectOk (← Cli.Session.open b inst) "open ext base"
  discard <| b.handle inst sess ["insert", "ext_note", "{\"target\":42,\"label\":\"alpha\"}"]
  discard <| b.handle inst sess ["insert", "ext_note", "{\"target\":7,\"label\":\"beta\"}"]
  let res ← b.handle inst sess ["query", "notesForExtAuthor", "42"]
  check ((res.getObjValAs? Bool "ok").toOption == some true) s!"notesForExtAuthor ran: {res}"
  let arr := (res.getObjValAs? (Array Lean.Json) "result").toOption.getD #[]
  check (arr.size == 1 && (arr[0]!.getObjValAs? String "label").toOption == some "alpha")
    s!"ExtRef equality filter returned matching row: {res}"

/-- A query over both fixtures: a join, a null test, and a residual. -/
def unratedByAuthor (a : Ref Author) : DbM (Array (Stored Book × Stored Author)) :=
  select [Book, Author]
    (fun (b, au) => b.val.author == au.ref && au.ref == a && b.val.rating.isNone
      && b.val.title.length > 3)
    (.key fun (b, _) => b.val.title)

private def fpDbPath : System.FilePath := ".lake" / "leandb_test_footprint.sqlite"

def testFootprints : IO Unit := do
  let q : QueryEntry := query% unratedByAuthor
  -- static: recorded by the tactic under the def, read by query%
  check (q.params == [("a", "Ref Author")]) s!"params: {q.params}"
  let f := q.footprint
  check (f.columns.contains ("Book", "author") && f.columns.contains ("Book", "rating")
    && f.columns.contains ("Author", "id")) s!"static footprint columns: {f.columns}"
  check (f.residual) "the title-length conjunct is residual"
  -- resolved against the base: type names become table names
  let b : Base := { name := "fp", tables := [CliTable.of Author, CliTable.of Book], queries := [q] }
  let r := b.resolveFootprint f
  check (r.columns.contains ("book", "rating") && r.tables.contains "author") s!"resolved: {r.columns}"
  -- run it under its name: the log stores the plan as data, attributed
  if ← fpDbPath.pathExists then IO.FS.removeFile fpDbPath
  let inst := Instance.ofPath fpDbPath
  let sess ← expectOk (← Cli.Session.open b inst) "open"
  let ada ← b.handle inst sess ["insert", "author", "{\"name\":\"Ada\",\"age\":36}"]
  let adaId := ((ada.getObjVal? "row" >>= (·.getObjValAs? Nat "id")).toOption.getD 0)
  discard <| b.handle inst sess ["insert", "book", s!"\{\"title\":\"Notes\",\"author\":{adaId}}"]
  let res ← b.handle inst sess ["query", "unratedByAuthor", toString adaId]
  check ((res.getObjValAs? Bool "ok").toOption == some true) s!"query ran: {res}"
  let log ← b.handle inst sess ["log", "1"]
  let entry := ((log.getObjValAs? (Array Lean.Json) "entries").toOption.getD #[])[0]!
  check ((entry.getObjValAs? String "query").toOption == some "unratedByAuthor") s!"log names the query: {entry}"
  let plan := (entry.getObjVal? "plan").toOption.getD Lean.Json.null
  check ((plan.getObjVal? "footprint" >>= (·.getObjValAs? (Array String) "columns")).toOption.getD #[] |>.contains "book.rating")
    s!"log footprint has book.rating: {plan}"
  check ((plan.getObjVal? "plan" >>= (·.getObjValAs? String "kind")).toOption == some "and") s!"plan stored as data: {plan}"
  -- the insert was not attributed to a query
  let log ← b.handle inst sess ["log", "3"]
  let entries := (log.getObjValAs? (Array Lean.Json) "entries").toOption.getD #[]
  check (entries.any fun e => (e.getObjValAs? String "verb").toOption == some "insert"
    && (e.getObjVal? "query").toOption == some Lean.Json.null) "inserts carry no query name"
  -- changed columns: drop book.rating (a base without it)
  let v2Book : TableSpec := { Entity.spec Book with columns := (Entity.spec Book).columns.filter (·.name != "rating") }
  let changed := Cli.changedColumns b.specs [Entity.spec Author, v2Book]
  check (changed == [("book", "rating")]) s!"changed columns: {changed}"
  check ((Cli.changedColumns b.specs [Entity.spec Author]) == [("book", "*")]) "dropped table touches everything"
  -- impact: a base whose Book lost its rating column sees the query and its logged run
  let b2 : Base := { name := "fp", tables := [CliTable.of Author, CliTable.of Marker], queries := [q] }
  let sess2 ← expectOk (← Cli.Session.open b2 inst) "open under the changed base"
  let st ← b2.handle inst sess2 ["migrate", "status"]
  let impact := (st.getObjValAs? (Array Lean.Json) "impact").toOption.getD #[]
  check (impact.any fun i => (i.getObjValAs? String "query").toOption == some "unratedByAuthor"
      && (i.getObjValAs? Nat "logged_runs").toOption == some 1) s!"impact names the query and its run: {st}"
  check (((st.getObjValAs? (Array String) "changed").toOption.getD #[]).contains "book.*") s!"changed lists book.*: {st}"
  -- The historical window is explicit, and static impact survives a disabled scan.
  for _ in [0:2] do
    discard <| b.handle inst sess ["query", "unratedByAuthor", toString adaId]
  let limited := { b2 with log := { impactLimit := 1 } }
  let limitedSess ← expectOk (← Cli.Session.open limited inst) "open with an impact budget"
  let limitedStatus ← limited.handle inst limitedSess ["migrate", "status"]
  let window := (limitedStatus.getObjVal? "impact_log").toOption.getD .null
  check ((window.getObjValAs? Nat "limit").toOption == some 1 &&
    (window.getObjValAs? Nat "scanned").toOption == some 1 &&
    (window.getObjValAs? Bool "truncated").toOption == some true) s!"bounded impact window: {limitedStatus}"
  let limitedImpact := (limitedStatus.getObjValAs? (Array Lean.Json) "impact").toOption.getD #[]
  check (limitedImpact.any fun i => (i.getObjValAs? Nat "logged_runs").toOption == some 1)
    "impact counts only the recent window"
  let staticOnly := { b2 with log := { impactLimit := 0 } }
  let staticSess ← expectOk (← Cli.Session.open staticOnly inst) "open with historical scans disabled"
  let staticStatus ← staticOnly.handle inst staticSess ["migrate", "status"]
  let staticImpact := (staticStatus.getObjValAs? (Array Lean.Json) "impact").toOption.getD #[]
  check (staticImpact.any fun i => (i.getObjValAs? String "query").toOption == some "unratedByAuthor" &&
    (i.getObjValAs? Nat "logged_runs").toOption == some 0) "static impact does not depend on history"
  let unchanged ← b.handle inst sess ["migrate", "status"]
  check ((unchanged.getObjVal? "impact_log").toOption.isNone &&
    ((unchanged.getObjValAs? (Array String) "notes").toOption.getD #[]).contains "schema already up to date")
    "an unchanged schema returns before computing impact"
  let migration : Migration := {
    fromFingerprint := fingerprint b.specs
    toFingerprint := fingerprint b2.specs
    snapshot := b2.specs }
  let chained := { limited with chain := some { origin := b.specs, migrations := [migration] } }
  let chainSess ← expectOk (← Cli.Session.open chained inst) "open versioned impact fixture"
  let chainStatus ← chained.handle inst chainSess ["migrate", "status"]
  let chainWindow := (chainStatus.getObjVal? "impact_log").toOption.getD .null
  check ((chainWindow.getObjValAs? Nat "scanned").toOption == some 1 &&
    (chainWindow.getObjValAs? Bool "truncated").toOption == some true) s!"chain impact is bounded too: {chainStatus}"

def testLogPolicy : IO Unit := do
  let .ok defaults := LogConfig.ofSettings {} none none | throw <| IO.userError "default log config failed"
  check (defaults.maxEntries.isNone && defaults.impactLimit == 1000) "preserve history by default"
  let .ok overrides := LogConfig.ofSettings { maxEntries := some 9 } (some "unlimited") (some "0") |
    throw <| IO.userError "log overrides failed"
  check (overrides.maxEntries.isNone && overrides.impactLimit == 0) "explicit unlimited and zero scan"
  for s in ["", "-1", "oops", "9223372036854775807", "18446744073709551616"] do
    check ((LogConfig.ofSettings {} (some s) none).toOption.isNone) s!"bad retention {s}"
    check ((LogConfig.ofSettings {} none (some s)).toOption.isNone) s!"bad impact limit {s}"
  let path : System.FilePath := ".lake/leandb_test_log_policy.sqlite"
  if ← path.pathExists then IO.FS.removeFile path
  let conn ← expectOk (← openDb path schema) "open log-policy fixture"
  for id in [2, 5, 9, 17, 30] do
    conn.raw.exec s!"INSERT INTO _leandb_log(id,verb,detail,ok,rows) VALUES ({id},'insert','fixture',1,0)"
  let reopened ← expectOk (← openDbRaw path) "reopen with default retention"
  check ((← expectOk (← (readLog 10).run reopened) "default history").size == 5) "default open never prunes"
  let conn ← expectOk (← openDb path schema { maxEntries := some 3 }) "open with retention"
  let kept ← expectOk (← (readLog 10).run conn) "retained history"
  check (kept.map (fun j => (j.getObjValAs? Nat "id").toOption.getD 0) == #[30, 17, 9])
    "retention keeps the newest entries despite id gaps"
  for i in [0:7] do
    discard <| expectOk (← (insert Author ⟨s!"author-{i}", i⟩).run conn) "logged write"
    let entries ← expectOk (← (readLog 10).run conn) "batched retention"
    check (entries.size <= 5) "a long-lived connection stays within its retention batch"
  let entries ← expectOk (← (readLog 10).run conn) "history after seven writes"
  check (entries.size == 4) "retention runs repeatedly without reopening"
  let removed ← expectOk (← (pruneLog 1).run conn) "manual prune"
  check (removed == 3) "manual prune returns the deleted count"
  check ((← expectOk (← (fetchAll Author).run conn) "application rows").size == 7)
    "pruning never deletes application data"
  let b : Base := { name := "log_policy", tables := [CliTable.of Author, CliTable.of Book] }
  let inst := Instance.ofPath path
  let sess ← expectOk (← Cli.Session.open b inst) "CLI log session"
  let cleared ← b.handle inst sess ["log", "prune", "0"]
  check ((cleared.getObjValAs? Nat "deleted").toOption == some 1) "CLI can clear history explicitly"
  let bad ← b.handle inst sess ["log", "prune", "-1"]
  check ((bad.getObjValAs? String "code").toOption == some "usage") "invalid prune is a usage error"
  discard <| expectOk (← (insert Author ⟨"before-disable", 1⟩).run conn) "write before disabling logs"
  let disabled ← expectOk (← openDb path schema { maxEntries := some 0 }) "disable logging"
  discard <| expectOk (← (insert Author ⟨"no-log", 1⟩).run disabled) "writes still work without logs"
  check ((← expectOk (← (readLog 10).run disabled) "disabled history").isEmpty) "zero clears and disables logs"
  -- Only select plans enter the scan; the one-row lookahead is not parsed.
  let plan := "{\"footprint\":{\"columns\":[\"author.age\"]}}"
  for q in ["old", "new"] do
    let st ← disabled.raw.prepare "INSERT INTO _leandb_log(verb,detail,ok,rows,query,plan) VALUES ('select','fixture',1,0,?,?)"
    st.bindText 1 q
    st.bindText 2 plan
    st.exec
  disabled.raw.exec "INSERT INTO _leandb_log(verb,detail,ok,rows,plan) VALUES ('insert','ignored',1,0,'not-json')"
  let scan ← scanLogFootprints disabled 1
  check (scan.entries == #[(some "new", [("author", "age")])] && scan.truncated)
    "scan counts select plans only, newest first, with truncation"
  let exact ← scanLogFootprints disabled 2
  check (exact.entries.size == 2 && !exact.truncated) "exact window is not truncated"
  let zero ← scanLogFootprints disabled 0
  check (zero.entries.isEmpty && zero.truncated) "zero scan parses no plans"
  -- Restoring reopens the file with the base's policy, not the raw defaults.
  let backup : System.FilePath := ".lake/leandb_test_log_policy_backup.sqlite"
  if ← backup.pathExists then IO.FS.removeFile backup
  backupTo disabled backup
  let retainedBase := { b with log := { maxEntries := some 1, impactLimit := 2 } }
  let retainedSess ← expectOk (← Cli.Session.open retainedBase inst) "configured restore session"
  let restored ← retainedBase.handle inst retainedSess ["restore", backup.toString]
  check ((restored.getObjValAs? Bool "ok").toOption == some true) s!"restore: {restored}"
  let restoredConn ← retainedSess.conn.get
  check (restoredConn.logConfig.maxEntries == some 1 && restoredConn.logConfig.impactLimit == 2)
    "restore preserves configured limits"
  check ((← expectOk (← (readLog 10).run restoredConn) "restored log").size == 1)
    "restore reapplies retention to restored history"
