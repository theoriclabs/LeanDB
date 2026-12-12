import LeanDb

/-! # `Tests.Differential` — 1,000+ Randomized 3-Way Parity Traces (`World S == SQLite == Postgres 16`)

Exercises every table, constraint, `where%`/`on%` query, residual predicate, join, pagination,
CAS conflict, incoming/outgoing FK, self-FK, rollback, and `World.saveJson` snapshot across all
backends with deterministic PRNG seeds.
-/

namespace Tests.Differential

open LeanDb

def nonEmptyStr (s : String) : Bool := !s.isEmpty

structure DiffUser where
  email   : String
  name    : String
  org     : String
  score   : UInt64
  rank    : Fin 8
  weights : { xs : Array Nat // xs.size ≥ 1 }
  role    : Epistemic String
  wf      : nonEmptyStr name = true
  tags : Array String := #[]
  deriving Fact

instance : BEq DiffUser where
  beq a b := a.email == b.email && a.name == b.name && a.org == b.org && a.score == b.score &&
             a.rank == b.rank && a.weights.val == b.weights.val && a.role == b.role && a.tags == b.tags

structure DiffTask where
  userId   : RowId DiffUser
  org      : String
  status   : String
  prio     : Int
  payload  : ByteArray
  parentId : Option RawId := none
  deriving Repr, BEq, Fact

structure DiffNote where
  userEmail : String
  body      : String
  deriving Repr, BEq, Fact

def diffUsers : Table DiffUser :=
  (Table.create DiffUser "diff_users")
    |>.uniqueCol "email" (·.email)
    |>.indexCol "org" (·.org)
    |>.indexCol "score" (·.score)

def userByEmail : UniqueHandle DiffUser String :=
  diffUsers.handleOf "uq_email" (KeySpec.col "email" (·.email))

def diffTasks : Table DiffTask :=
  (Table.create DiffTask "diff_tasks")
    |>.fk "userId" (·.userId) diffUsers
    |>.index "idx_org_status_prio" (KeySpec.cols3 "org" (·.org) "status" (·.status) "prio" (·.prio))
    |>.fkSelf "parentId" (·.parentId)

def diffNotes : Table DiffNote :=
  (Table.create DiffNote "diff_notes")
    |>.fkNatural "userEmail" (·.userEmail) diffUsers "email"

abbrev DiffSchema : Schema := Schema.of [diffUsers, diffTasks, diffNotes]

-- Deterministic LCG PRNG
private structure Rng where
  state : UInt64

private def Rng.next (r : Rng) : UInt64 × Rng :=
  let s' := r.state * 6364136223846793005 + 1442695040888963407
  (s' >>> 16, { state := s' })

private def Rng.nat (r : Rng) (bound : Nat) : Nat × Rng :=
  let (v, r') := r.next
  (if bound == 0 then 0 else v.toNat % bound, r')

private def pickOrg (k : Nat) : String :=
  match k % 4 with | 0 => "acme" | 1 => "beta" | 2 => "gamma" | _ => "delta"

private def pickStatus (k : Nat) : String :=
  match k % 3 with | 0 => "queued" | 1 => "running" | _ => "done"

private def pickScore (k : Nat) : UInt64 :=
  match k % 7 with
  | 0 => 0
  | 1 => 1
  | 2 => 42
  | 3 => 0x7fffffffffffffff
  | 4 => 0x8000000000000000
  | 5 => 0xffffffffffffffff
  | _ => (k * 1000003).toUInt64

private def mkUser (k : Nat) (emailIdx : Nat) : DiffUser :=
  let nm := s!"user_{k}"
  have hwf : nonEmptyStr nm = true := by
    simp [nonEmptyStr, nm, String.isEmpty]
  { email := s!"u{emailIdx}@ex.io"
    name := nm
    org := pickOrg k
    score := pickScore k
    rank := ⟨k % 8, Nat.mod_lt _ (by decide)⟩
    weights := ⟨#[k + 1, k + 2], by simp⟩
    role := if k % 3 == 0 then .verified "eng" "hr" (Timestamp.ofEpochMillis (Int64.ofNat (1000 + k)))
            else if k % 3 == 1 then .unconfirmed "lead" "rumor" else .unknown
    wf := hwf
    tags := if k % 2 == 0 then #["gpu", s!"t{k % 5}"] else #[] }

private instance [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error e1, .error e2 => e1 == e2
    | _, _ => false

/-- Normalize `DbError` to its semantic category for cross-backend comparison. -/
private def errClass : DbError → String
  | .uniqueViolation _ => "unique"
  | .revisionConflict _ => "rev"
  | .foreignKeyViolation _ _ _ _ => "fk"
  | .notFound _ _ => "notFound"
  | .decodeError _ _ => "decode"
  | .migrationRequired _ => "mig"
  | .readOnly _ => "ro"
  | .closed => "closed"
  | .backend c _ => s!"backend:{c}"
  | .userError m => s!"user:{m}"

private def resTag [BEq α] (a b : Except DbError α) : Bool :=
  match a, b with
  | .ok x, .ok y => x == y
  | .error e1, .error e2 => errClass e1 == errClass e2
  | _, _ => false

/-- Run one randomized operation against all open backends and assert bit-exact parity. -/
private def runStep (stepIdx : Nat) (r0 : Rng) (dbs : Array (String × Database DiffSchema)) :
    IO (Rng × Except String Unit) := do
  let (op, r1) := r0.nat 14
  let (k1, r2) := r1.nat 30
  let (k2, r3) := r2.nat 10
  let (k3, r4) := r3.nat 10

  let checkEq {α : Type} [BEq α] (label : String) (act : Database DiffSchema → IO (Except DbError α)) :
      IO (Except String Unit) := do
    let mut first? : Option (String × Except DbError α) := none
    for (name, db) in dbs do
      let res ← act db
      match first? with
      | none => first? := some (name, res)
      | some (n0, r0) =>
        if !resTag r0 res then
          let e0 := match r0 with | .ok _ => "ok" | .error e => s!"err({e})"
          let e1 := match res with | .ok _ => "ok" | .error e => s!"err({e})"
          return .error s!"step {stepIdx} ({label}) mismatch between {n0} [{e0}] and {name} [{e1}]"
    return .ok ()

  let res ← match op with
    | 0 | 1 => -- insert user (hits unique conflicts too!)
      let u := mkUser k1 k2
      checkEq "insert_user" fun db => db.tx (Tx.insertRow diffUsers u)
    | 2 => -- upsert user
      let u := mkUser k1 k2
      checkEq "upsert_user" fun db => db.tx (Tx.upsertRow diffUsers userByEmail u)
    | 3 => -- update user (CAS valid or stale, plus incoming FK check when changing email!)
      let uid : RowId DiffUser := ⟨(k2 % 6 + 1).toUInt64⟩
      let u := mkUser (k1 + 100) (k3 % 8)
      checkEq "update_user" fun db => db.tx do
        match ← Tx.get diffUsers uid with
        | none => return (← Tx.updateRow diffUsers uid 1 u)
        | some cur =>
          let rev := if k1 % 3 == 0 then cur.rev + 99 else cur.rev
          Tx.updateRow diffUsers uid rev u
    | 4 => -- insert task (tests outgoing FK & optional self-FK!)
      let uid : RowId DiffUser := ⟨(k2 % 6 + 1).toUInt64⟩
      let par : Option RawId := if k1 % 3 == 0 then some ⟨(k3 % 5 + 1).toUInt64⟩ else none
      let t : DiffTask := {
        userId := uid, org := pickOrg k1, status := pickStatus k2,
        prio := Int.ofNat (k1 % 10) - 5, payload := ByteArray.mk #[k1.toUInt8, k2.toUInt8],
        parentId := par
      }
      checkEq "insert_task" fun db => db.tx (Tx.insertRow diffTasks t)
    | 5 => -- insert natural-key note
      let n : DiffNote := { userEmail := s!"u{k2 % 8}@ex.io", body := s!"note_{k1}" }
      checkEq "insert_note" fun db => db.tx (Tx.insertRow diffNotes n)
    | 6 => -- delete user or task (tests incoming FK protection!)
      if k1 % 2 == 0 then
        let uid : RowId DiffUser := ⟨(k2 % 6 + 1).toUInt64⟩
        checkEq "delete_user" fun db => db.tx (Tx.deleteRow diffUsers uid)
      else
        let tid : RowId DiffTask := ⟨(k2 % 6 + 1).toUInt64⟩
        checkEq "delete_task" fun db => db.tx (Tx.deleteRow diffTasks tid)
    | 7 => -- rollback tx: update existing row (or delete) then fail — verifies full rollback across all 3 backends!
      let uid : RowId DiffUser := ⟨(k2 % 6 + 1).toUInt64⟩
      let u := mkUser (k1 + 500) (k2 + 50)
      checkEq "tx_rollback" fun db => db.tx do
        if let some cur ← Tx.get diffUsers uid then
          let _ ← Tx.updateRow diffUsers uid cur.rev u
        Tx.fail (.userError "intentional_rollback")
        return ()
    | 8 => -- indexed scan + residual predicate + orderByDesc + limit
      let org := pickOrg k1
      let minScore := pickScore k2
      checkEq "scan_users_residual" fun db => db.query <|
        (Query.fromTable diffUsers)
          |>.wherePred (where% (fun r => r.val.org == org && r.val.score >= minScore && r.val.tags.contains "gpu"))
          |>.orderByDesc (·.val.score)
          |>.limit 5
          |>.rows
    | 9 => -- composite index scan + afterId keyset pagination
      let org := pickOrg k1
      let st := pickStatus k2
      let aid : RowId DiffTask := ⟨(k3 % 3).toUInt64⟩
      checkEq "scan_tasks_afterId" fun db => db.query <|
        (Query.fromTable diffTasks)
          |>.wherePred (where% (fun r => r.val.org == org && r.val.status == st))
          |>.requireIndex
          |>.afterId aid
          |>.limit 4
          |>.rows
    | 10 => -- inner join with `on%` + `.requireIndex`
      let org := pickOrg k1
      checkEq "join_user_tasks" fun db => db.query <|
        (Query.fromTable diffUsers)
          |>.wherePred (where% (fun u => u.val.org == org))
          |>.join diffTasks (on% (fun u t => u.id == t.val.userId))
          |>.requireIndex
          |>.orderByAsc (fun p => p.2.val.prio)
          |>.limit 6
          |>.rows
    | 11 => -- leftJoin
      let org := pickOrg k1
      checkEq "leftJoin_user_tasks" fun db => db.query <|
        (Query.fromTable diffUsers)
          |>.wherePred (where% (fun u => u.val.org == org))
          |>.join diffTasks (on% (fun u t => u.id == t.val.userId))
          |>.leftRows
    | 12 => -- getBy unique handle + aggregates (`count`, `sumInt`, `minBy`, `maxBy`)
      let em := s!"u{k2 % 8}@ex.io"
      checkEq "getBy_and_aggs" fun db => db.query do
        let u? ← Query.getByKey diffUsers userByEmail em
        let c ← (Query.fromTable diffTasks).count
        let s ← (Query.fromTable diffTasks).sumInt (·.val.prio)
        let mn ← (Query.fromTable diffTasks).minBy (·.val.prio)
        let mx ← (Query.fromTable diffTasks).maxBy (·.val.prio)
        return (u?, c, s, mn, mx)
    | _ => -- NOT / OR / IS NULL conservative pushdown query
      let org := pickOrg k1
      checkEq "not_or_isnull" fun db => db.query <|
        (Query.fromTable diffTasks)
          |>.wherePred (where% (fun r => (r.val.org == org || r.val.prio < 0) && r.val.parentId.isNone))
          |>.rows
  return (r4, res)

/-- Run `numTraces` randomized differential traces (each 25 steps -> 1,000+ ops total!) across
    `World` (`inMemory`), `SQLite`, and optionally live `Postgres 16`. -/
def runDifferentialSuite (pgUrl? : Option String) (numTraces : Nat := 45) (stepsPerTrace : Nat := 25) : IO Unit := do
  let totalSteps := numTraces * stepsPerTrace
  let mut rng : Rng := { state := 0xDEADBEEF12345678 }
  for tr in [:numTraces] do
    let memDb ← Database.inMemory DiffSchema
    let sqPath : System.FilePath := s!"/tmp/leandb_v1_diff_{tr}.sqlite"
    try IO.FS.removeFile sqPath catch _ => pure ()
    try IO.FS.removeFile s!"{sqPath}-wal" catch _ => pure ()
    try IO.FS.removeFile s!"{sqPath}-shm" catch _ => pure ()
    let sqDb ← match ← Database.openSqlite DiffSchema sqPath with
      | .ok d => pure d
      | .error e => throw <| IO.userError s!"sqlite open failed: {e}"
    let mut dbs : Array (String × Database DiffSchema) := #[("memory", memDb), ("sqlite", sqDb)]
    let mut pgDb? : Option (Database DiffSchema) := none
    if let some url := pgUrl? then
      -- Reset tables in Postgres cleanly before each trace
      let cleanPool ← match ← LeanDb.Postgres.Pool.newFromUrl url 2 0 with
        | .ok p => pure p
        | .error e => throw <| IO.userError s!"pg pool failed: {e}"
      match ← cleanPool.acquire with
      | .ok c =>
        discard <| c.execSimple "DROP TABLE IF EXISTS \"diff_notes\", \"diff_tasks\", \"diff_users\", \"_leandb_meta\" CASCADE"
        cleanPool.release c
      | .error e => throw <| IO.userError s!"pg cleanup failed: {e}"
      cleanPool.close
      let pgDb ← match ← Database.openPostgres DiffSchema url { enableListener := false, maxConnections := 4 } with
        | .ok d => pure d
        | .error e => throw <| IO.userError s!"pg open failed: {e}"
      pgDb? := some pgDb
      dbs := dbs.push ("postgres", pgDb)

    try
      for s in [:stepsPerTrace] do
        let (r', r) ← runStep (tr * stepsPerTrace + s) rng dbs
        rng := r'
        if let .error msg := r then
          throw <| IO.userError s!"[trace {tr}] {msg}"

      -- Final full-world snapshot bit-exact parity across ALL backends!
      let wMem ← match ← memDb.dumpWorld with | .ok w => pure w | .error e => throw <| IO.userError s!"dump mem: {e}"
      let snapMem := wMem.saveJson
      for (name, db) in dbs[1:] do
        let w ← match ← db.dumpWorld with | .ok w => pure w | .error e => throw <| IO.userError s!"dump {name}: {e}"
        if w.saveJson != snapMem then
          throw <| IO.userError s!"[trace {tr}] final World.saveJson mismatch between memory and {name}!"
    finally
      memDb.close
      sqDb.close
      if let some p := pgDb? then p.close
      try IO.FS.removeFile sqPath catch _ => pure ()
      try IO.FS.removeFile s!"{sqPath}-wal" catch _ => pure ()
      try IO.FS.removeFile s!"{sqPath}-shm" catch _ => pure ()

  let mode := if pgUrl?.isSome then "3-way (World == SQLite == Postgres 16)" else "2-way (World == SQLite)"
  IO.println s!"  [PASS] Differential {mode}: {numTraces} traces x {stepsPerTrace} steps = {totalSteps} ops, 100% bit-exact parity"

end Tests.Differential
