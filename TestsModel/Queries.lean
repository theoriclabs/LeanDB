import LeanDb.Native

namespace ModelQueries
open LeanDb.Model

/- The declaration order deliberately differs from the labels' SQL order. -/
inductive Gpu where
  | zCuda | mGpu | aGpu
  deriving Domain, BEq, Repr

local instance : FieldType (Option Nat) := ⟨.scalar, ⟨.number, false⟩⟩

structure Job where
  gpu : Gpu
  priority : Option Nat
  label : String
  active : Bool
  queuedAt : Instant
  deriving Entity

native_schema% QuerySchema := Job

def seed (past future : Instant) : DB Nat := do
  for index in [1:13] do
    let job : Job := match index with
      | 1 => ⟨.zCuda, some 8, "X%_\\' OR 1=1", true, past⟩
      | 2 => ⟨.aGpu, some 8, "x%_\\' or 1=1", true, future⟩
      | 3 => ⟨.mGpu, none, "Xq", true, past⟩
      | 4 => ⟨.aGpu, some 2, "Étage", true, future⟩
      | 5 => ⟨.zCuda, none, "étage", true, past⟩
      | 6 => ⟨.mGpu, none, "hidden", false, future⟩
      | 10 => ⟨.aGpu, some 8, "regular", true, past⟩
      | 12 => ⟨.aGpu, some 8, "regular", true, future⟩
      | _ => ⟨.aGpu, some 8, "regular", false, future⟩
    discard <| Job.insert job
  DB.queryCount (T := Job) [.on Job.activePath (.eq true)]

structure PageSummary where
  ids : Array String
  next : Option PageCursor
  total : Option Nat := none
  deriving BEq, Repr

private def summarize (page : PageResult (Row Job)) : PageSummary :=
  ⟨page.rows.map (·.id.key), page.nextCursor, page.totalCount⟩

private def walk (dir : OrderDir) : Query (Array PageSummary) := do
  let mut pages := #[]
  let mut cursor := none
  for _ in [:8] do
    let page ← Query.queryPage [.on Job.activePath (.eq true)] (.byColumn Job.priorityPath dir) 2 cursor
    pages := pages.push (summarize page)
    cursor := page.nextCursor
    if cursor.isNone then break
  return pages

structure Report where
  asc : Array PageSummary
  desc : Array PageSummary
  gpu : PageSummary
  instant : PageSummary
  bool : PageSummary
  zero : PageSummary
  counts : Array Nat
  gpus : Array Gpu
  priorities : Array (Option Nat)
  flags : Array Bool
  instants : Array Int
  deriving BEq, Repr

def workload (future : Instant) : Query Report := do
  let asc ← walk .asc
  let desc ← walk .desc
  let gpu ← Query.queryPage [.on Job.activePath (.eq true)] (.byColumn Job.gpuPath .asc) 4
  let instant ← Query.queryPage [.on Job.activePath (.eq true)] (.byColumn Job.queuedAtPath .asc) 3
  let bool ← Query.queryPage [] (.byColumn Job.activePath .asc) 5
  let zero ← Query.queryPage [] (.byColumn Job.gpuPath .asc) 0
  let countGpu ← Query.queryCount (T := Job) [.on Job.activePath (.eq true), .on Job.gpuPath (.eq .aGpu)]
  let countPast ← Query.queryCount (T := Job) [.on Job.activePath (.eq true), .on Job.queuedAtPath (.lt future)]
  let countPrefix ← Query.queryCount (T := Job) [.on Job.labelPath (.likePrefix "X%_\\'")]
  let countContains ← Query.queryCount (T := Job) [.on Job.labelPath (.ilikeContains "%_\\' OR 1=1")]
  let countAccent ← Query.queryCount (T := Job) [.on Job.labelPath (.ilikeContains "ÉT")]
  let countNull ← Query.queryCount (T := Job) [.on Job.priorityPath (.eq none)]
  let countOther ← Query.queryCount (T := Job) [.on Job.activePath (.eq true), .on Job.priorityPath (.ne (some 8))]
  let countOrderedNull ← Query.queryCount (T := Job) [.on Job.priorityPath (.ge none)]
  let countRange ← Query.queryCount (T := Job) [.on Job.priorityPath (.gt (some 1)), .on Job.priorityPath (.le (some 2))]
  let gpus ← Query.queryDistinct (.of Job.gpuPath) [.on Job.activePath (.eq true)]
  let priorities ← Query.queryDistinct (.of Job.priorityPath) [.on Job.activePath (.eq true)]
  let flags ← Query.queryDistinct (.of Job.activePath) []
  let instants ← Query.queryDistinct (.of Job.queuedAtPath) []
  return {
    asc, desc, gpu := summarize gpu, instant := summarize instant, bool := summarize bool, zero := summarize zero,
    counts := #[countGpu, countPast, countPrefix, countContains, countAccent, countNull, countOther, countOrderedNull, countRange],
    gpus, priorities, flags, instants := instants.map (·.value) }

def resume (cursor : PageCursor) : Query PageSummary := do
  let page ← Query.queryPage [.on Job.activePath (.eq true)] (.byColumn Job.priorityPath .asc) 2 (some cursor)
  return summarize page

def oversizedPredicate : Query Nat :=
  Query.queryCount (T := Job) [.on Job.priorityPath (.eq (some 9223372036854775808))]

derive_requirements seed, workload, resume, oversizedPredicate

private def page (ids : Array String) (next : Option PageCursor := none) : PageSummary := ⟨ids, next, none⟩
private def cursor (id : String) (value : Option SqlParam) : Option PageCursor := some ⟨value, id⟩
private def priority (id : String) : Option PageCursor := cursor id (some (.integer 8))

def expected : Report where
  asc := #[page #["4", "1"] (priority "1"), page #["2", "10"] (priority "10"),
    page #["12", "3"] (cursor "3" none), page #["5"]]
  desc := #[page #["12", "10"] (priority "10"), page #["2", "1"] (priority "1"),
    page #["4", "5"] (cursor "5" none), page #["3"]]
  gpu := page #["2", "4", "10", "12"] (cursor "12" (some (.text "aGpu")))
  instant := page #["1", "3", "5"] (cursor "5" (some (.integer (-2))))
  bool := page #["6", "7", "8", "9", "11"] (cursor "11" (some (.integer 0)))
  zero := page #[]
  counts := #[4, 4, 1, 2, 1, 3, 3, 0, 1]
  gpus := #[.aGpu, .mGpu, .zCuda]
  priorities := #[some 2, some 8, none]
  flags := #[false, true]
  instants := #[-2, 10]

/-- The cursor's original row need not be in the result set, or even in the table. -/
def missingCursor : PageCursor := ⟨some (.integer 8), "8"⟩

def expectedResume : PageSummary := page #["10", "12"] (priority "12")

def badCursors : List PageCursor :=
  [⟨some (.text "8"), "8"⟩, ⟨some (.integer 8), "08"⟩, ⟨none, "0"⟩]

def times : IO (Instant × Instant) := do
  let (.ok past, .ok future) := (Instant.ofEpochSeconds (-2), Instant.ofEpochSeconds 10)
    | throw (IO.userError "invalid query fixture instants")
  return (past, future)

private def fromMemory (result : Except Memory.Fault A) : IO A :=
  result.mapError (fun fault => IO.userError (reprStr fault)) |> IO.ofExcept

def checkReport (backend : String) (report : Report) : IO Unit := do
  unless report == expected do
    throw (IO.userError s!"{backend} query report differs from expected:\n{repr report}")

private def runMemory (past future : Instant) : IO Unit := do
  let (seeded, store) ← fromMemory (Memory.run (seed past future))
  unless seeded == 7 do throw (IO.userError "Memory command query saw the wrong count")
  let (report, _) ← fromMemory (Memory.run (workload future) store)
  checkReport "Memory" report
  let (resumed, _) ← fromMemory (Memory.run (resume missingCursor) store)
  unless resumed == expectedResume do throw (IO.userError "Memory skipped the wrong cursor rows")
  for bad in badCursors do
    let .error (.invalidQuery _) := Memory.run (resume bad) store
      | throw (IO.userError "Memory accepted an invalid cursor")
  let .error (.invalidQuery _) := Memory.run oversizedPredicate store
    | throw (IO.userError "Memory accepted an out-of-range integer")

private def runSQLite (past future : Instant) : IO Unit := do
  match ← LeanDb.withDb ":memory:" (LeanDb.IsSchema.specs QuerySchema) do
    let .ok (.ok 7) ← LeanDb.Native.runCommand (s := QuerySchema)
      (seed.withResources seed.Requirements.infer past future)
      | throw (.sqlite "SQLite command query saw the wrong count")
    let .ok (.ok report) ← LeanDb.Native.runQuery (s := QuerySchema)
      (workload.withResources workload.Requirements.infer future)
      | throw (.sqlite "SQLite query workload failed")
    unless report == expected do throw (.sqlite s!"SQLite query report differs from expected:\n{repr report}")
    let .ok (.ok resumed) ← LeanDb.Native.runQuery (s := QuerySchema)
      (resume.withResources resume.Requirements.infer missingCursor)
      | throw (.sqlite "SQLite could not resume from a missing cursor")
    unless resumed == expectedResume do throw (.sqlite "SQLite skipped the wrong cursor rows")
    for bad in badCursors do
      let .ok (.error (.invalidQuery _)) ← LeanDb.Native.runQuery (s := QuerySchema)
        (resume.withResources resume.Requirements.infer bad)
        | throw (.sqlite "SQLite accepted an invalid cursor")
    let .ok (.error (.invalidQuery _)) ← LeanDb.Native.runQuery (s := QuerySchema)
      (oversizedPredicate.withResources oversizedPredicate.Requirements.infer)
      | throw (.sqlite "SQLite accepted an out-of-range integer")
  with
  | .ok () => pure ()
  | .error fault => throw (IO.userError fault.message)

def run : IO Unit := do
  let (past, future) ← times
  runMemory past future
  runSQLite past future
  IO.println "model queries: Memory and SQLite conformance passed"

end ModelQueries
