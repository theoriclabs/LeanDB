import TestsModel.Twin

local instance : LeanDb.Model.FieldType (Option Nat) := ⟨.scalar, ⟨.number, false⟩⟩

namespace TestsModel.Views

open LeanDb.Model

inductive Device where
  | gpu | cpu
  deriving Domain, Repr, BEq

structure Sample where
  device : Device
  tag : String
  rank : Option Nat
  label : String
  privateNotes : String
  deriving Entity

constraint Sample.byDeviceRank : unique (device, rank, label)
constraint Sample.byDeviceTagRank : unique (device, tag, rank, label)

-- Declare the portable view before any native representation of Sample exists.
view% SampleCard from Sample where
  fields := [id, label]
  filterBy := [device : Device, tag : Option String]
  orderBy := [rank]
  defaultOrder := .asc .rank
  page := .cursor (defaultLimit := 2, maxLimit := 3)
  requireIndex := true

derive_requirements SampleCard.query

native_schema% SampleSchema := Sample

private def hostileTag : String := "x' OR 1=1 -- %_"

private def seed : DB Unit := do
  discard <| Sample.insert ⟨.gpu, hostileTag, some 7, "first tie", "private a"⟩
  discard <| Sample.insert ⟨.gpu, hostileTag, some 7, "second tie", "private b"⟩
  discard <| Sample.insert ⟨.gpu, hostileTag, none, "null rank", "private c"⟩
  discard <| Sample.insert ⟨.gpu, "other", some 1, "smallest", "private d"⟩
  discard <| Sample.insert ⟨.cpu, hostileTag, some 0, "other device", "private e"⟩

derive_requirements seed

private def display (page : PageResult SampleCard) : String :=
  reprStr (page.rows.map (·.label), page.nextCursor, page.totalCount)

private def expected (labels : Array String) (cursor : Option PageCursor := none) : String :=
  reprStr (labels, cursor, (none : Option Nat))

private def modelViews : IO Unit := do
  let tables := [Table.of SampleSchema Sample]
  scenario SampleSchema "views" do
    discard <| command tables "seed views" (fun () => "ok") seed (seed.withResources seed.Requirements.infer)
    let read := fun label (params : SampleCard.Params) =>
      query tables label display (SampleCard.query params)
        (SampleCard.query.withResources SampleCard.query.Requirements.infer params)
    let first ← read "optional equality parameter" { device := .gpu, tag := some hostileTag }
    check (first == expected #["first tie", "second tie"] (some ⟨some (.integer 7), "2"⟩)) first
    let next ← read "resume into NULL" {
      device := .gpu, tag := some hostileTag, cursor := some ⟨some (.integer 7), "2"⟩ }
    check (next == expected #["null rank"]) next
    let capped ← read "omit filter and cap descending page" { device := .gpu, dir := .desc, limit := 99 }
    check (capped == expected #["second tie", "first tie", "smallest"] (some ⟨some (.integer 1), "4"⟩)) capped
    let invalid ← read "reject malformed cursor" { device := .gpu, cursor := some ⟨some (.text "7"), "1"⟩ }
    check (invalid == "fault:storage.invalid_query") invalid
    let empty ← read "zero limit" { device := .gpu, limit := 0 }
    check (empty == expected #[]) empty
    let wire := (Ontology.Wire.codec (α := SampleCard)).encode
      { id := ← LeanDb.DbM.ofExcept ((Ontology.Ref.parse (T := Sample) "1").mapError fun _ => .sqlite "id")
        label := "first tie" }
    check (wire.compress.contains "first tie" && !wire.compress.contains "privateNotes") wire.compress
    let orderCodec := Ontology.Wire.codec (α := SampleCard.OrderField)
    check ((orderCodec.decode (.str "rank")).isOk && !(orderCodec.decode (.str "privateNotes")).isOk)
      "closed wire order"
    let params : SampleCard.Params := {
      device := .gpu
      tag := some hostileTag
      cursor := some ⟨some (.integer 7), "2"⟩
    }
    let paramsCodec := Ontology.Wire.codec (α := SampleCard.Params)
    check ((paramsCodec.decode (paramsCodec.encode params)).toOption == some params)
      "view parameters and cursor round trip"
    let page : PageResult SampleCard := { rows := #[], nextCursor := params.cursor }
    let pageCodec := Ontology.Wire.codec (α := PageResult SampleCard)
    check ((pageCodec.decode (pageCodec.encode page)).toOption == some page)
      "view page wire round trip"

structure NativeTask where
  team : String
  rank : Int64
  label : String
  privateNotes : String
  deriving LeanDb.Entity

instance : LeanDb.Indexes NativeTask :=
  ⟨#[{ columns := #["team", "rank"] }]⟩

schema% TaskSchema := NativeTask

view% TaskCard from NativeTask where
  fields := [label]
  filterBy := [team : String]
  orderBy := [rank]
  defaultOrder := .desc .rank
  page := .cursor (defaultLimit := 1, maxLimit := 2)
  requireIndex := true

view% TaskWithId from NativeTask where
  fields := [id, rank]
  filterBy := [team : String]
  orderBy := [rank]
  defaultOrder := .desc .rank
  page := .cursor (defaultLimit := 1, maxLimit := 2)
  requireIndex := true

private def nativeViews : IO Unit := do
  let run := LeanDb.withDb ":memory:" (LeanDb.IsSchema.specs TaskSchema) do
    discard <| LeanDb.insert NativeTask ⟨hostileTag, 12, "high", "server-only notes"⟩
    discard <| LeanDb.insert NativeTask ⟨hostileTag, 8, "low", "more notes"⟩
    discard <| LeanDb.insert NativeTask ⟨"other", 18, "unrelated", "more notes"⟩
    let params : TaskCard.Params := { team := hostileTag }
    let .ok plan := TaskCard.plan params | fail "failed to plan native view"
    let (sqlite, sqliteArgs) := plan.render .sqlite
    let (pg, pgArgs) := plan.render .postgres
    let sqlStart := "SELECT \"label\", \"rank\", \"id\" FROM \"native_task\" WHERE \"team\" = "
    let ordering := " ORDER BY \"rank\" DESC NULLS LAST, id DESC LIMIT "
    check (sqlite == sqlStart ++ "?" ++ ordering ++ "?") sqlite
    check (pg == sqlStart ++ "$1" ++ ordering ++ "$2") pg
    let expectedArgs : Array LeanDb.Col := #[.text hostileTag, .int 2]
    check (sqliteArgs == expectedArgs && pgArgs == expectedArgs) "view values and lookahead must be bound"
    let .ok explicit := TaskWithId.plan { team := hostileTag }
      | fail "failed to plan view with explicit ID and order columns"
    check ((explicit.render .sqlite).1.startsWith "SELECT \"id\", \"rank\" FROM")
      "explicit key columns must appear only once"
    let snapshot ← LeanDb.DbState.load (s := TaskSchema)
    let first := TaskCard.query (s := TaskSchema) params
    let .ok (.ok page) ← LeanDb.Read.run first | fail "native view failed"
    let .ok meaning := LeanDb.Read.denote first snapshot | fail "native view denotation failed"
    check (meaning == page) "native Read.denote parity"
    check (page.rows.map (·.label) == #["high"] && page.nextCursor == some ⟨some (.integer 12), "1"⟩)
      "hidden keys must form the next cursor"
    let .ok resumePlan := TaskCard.plan { params with cursor := page.nextCursor }
      | fail "failed to plan resumed native view"
    let (resumeSql, resumeArgs) := resumePlan.render .postgres
    check (resumeSql.contains "(\"rank\", id) < ($2, $3)" &&
      resumeArgs == #[.text hostileTag, .int 12, .int 1, .int 2]) "cursor seek SQL and binds"
    let .ok (.ok resumed) ← LeanDb.Read.run (TaskCard.query (s := TaskSchema) { params with cursor := page.nextCursor })
      | fail "native resumed view failed"
    check (resumed.rows.map (·.label) == #["low"] && resumed.nextCursor.isNone) "native resume page"
  if let .error err ← run then throw (IO.userError err.message)

private def runSingleTable : IO Unit := do
  modelViews
  nativeViews
  IO.println "Declarative views PASS"

end TestsModel.Views

namespace TestsModel.Views

open LeanDb.Model

structure Credentials where
  label : String
  hash : Ontology.PasswordHash
  deriving Entity

/-- error: view%: field hash requires a Wire instance for PasswordHash -/
#guard_msgs in
view% LeakyCard from Credentials where
  fields := [label, hash]
  orderBy := [label]
  defaultOrder := .asc .label
  page := .cursor (defaultLimit := 1, maxLimit := 2)

/-- error: view%: field hash requires a Wire instance for PasswordHash -/
#guard_msgs in
view% LeakyFilter from Credentials where
  fields := [label]
  filterBy := [hash : Ontology.PasswordHash]
  orderBy := [label]
  defaultOrder := .asc .label
  page := .cursor (defaultLimit := 1, maxLimit := 2)

/-- error: view%: field hash requires a Wire instance for PasswordHash -/
#guard_msgs in
view% LeakySort from Credentials where
  fields := [label]
  orderBy := [hash]
  defaultOrder := .asc .hash
  page := .cursor (defaultLimit := 1, maxLimit := 2)

structure NativeCredentials where
  label : String
  hash : Ontology.PasswordHash
  deriving LeanDb.Entity

/-- error: view%: field hash requires a Wire instance for PasswordHash -/
#guard_msgs in
view% NativeLeakyCard from NativeCredentials where
  fields := [hash]
  orderBy := [label]
  defaultOrder := .asc .label
  page := .cursor (defaultLimit := 1, maxLimit := 2)

/-- error: view%: missing index prefixes for TestsModel.Views.NativeTask: (rank) -/
#guard_msgs in
view% MissingIndex from NativeTask where
  fields := [label]
  filterBy := [team : Option String]
  orderBy := [rank]
  defaultOrder := .asc .rank
  page := .cursor (defaultLimit := 1, maxLimit := 2)
  requireIndex := true

/-- warning: view%: missing index prefixes for TestsModel.Views.NativeTask: (rank) -/
#guard_msgs in
view% IndexWarning from NativeTask where
  fields := [label]
  orderBy := [rank]
  defaultOrder := .asc .rank
  page := .cursor (defaultLimit := 1, maxLimit := 2)
  requireIndex := false

end TestsModel.Views

namespace TestsModel.Views

open LeanDb.Model

structure BenchmarkRun where
  label : String
  score : Option Nat
  internalNotes : String
  deriving Entity

structure RankedBenchmark where
  runId : Ref BenchmarkRun
  optionalRunId : Option (Ref BenchmarkRun)
  bucket : String
  rank : Nat
  label : String
  internalNotes : String
  deriving Entity

constraint RankedBenchmark.byBucketRank : unique (bucket, rank, label)

view% BenchmarkCard from RankedBenchmark where
  join := [run : BenchmarkRun on runId]
  fields := [id, run.label, label, run.id]
  filterBy := [bucket : String]
  orderBy := [rank]
  defaultOrder := .asc .rank
  page := .cursor (defaultLimit := 1, maxLimit := 2)
  requireIndex := true

view% OptionalBenchmarkCard from RankedBenchmark where
  join := [run : BenchmarkRun on optionalRunId]
  fields := [id, run.label, label, run.score, run.id]
  filterBy := [bucket : String]
  orderBy := [rank]
  defaultOrder := .asc .rank
  page := .cursor (defaultLimit := 2, maxLimit := 2)
  requireIndex := true

/-- error: view%: expected a reference to TestsModel.Views.BenchmarkRun -/
#guard_msgs in
view% IncorrectFk from RankedBenchmark where
  fields := [run.label]
  join := [run : BenchmarkRun on label]
  orderBy := [rank]
  defaultOrder := .asc .rank
  page := .cursor (defaultLimit := 1, maxLimit := 2)

native_schema% BenchSchema := BenchmarkRun, RankedBenchmark

derive_requirements BenchmarkCard.query, OptionalBenchmarkCard.query

private def seedJoin : DB Unit := do
  let a ← BenchmarkRun.insert ⟨"run a", some 11, "target internals a"⟩
  let b ← BenchmarkRun.insert ⟨"run b", none, "target internals b"⟩
  discard <| RankedBenchmark.insert ⟨a, some a, hostileTag, 3, "first", "base internals a"⟩
  discard <| RankedBenchmark.insert ⟨b, none, hostileTag, 3, "second", "base internals b"⟩
  discard <| RankedBenchmark.insert ⟨a, some b, hostileTag, 5, "third", "base internals c"⟩
  discard <| RankedBenchmark.insert ⟨b, none, "other", 0, "unrelated", "base internals d"⟩

private def insertMissingRun (requiredRun missingRun : Ref BenchmarkRun) : DB Unit := do
  discard <| RankedBenchmark.insert ⟨requiredRun, some missingRun, hostileTag, 7, "missing", ""⟩

derive_requirements seedJoin, insertMissingRun

private def showJoin (page : PageResult BenchmarkCard) : String :=
  reprStr (page.rows.map fun row => (row.id.key, row.label, row.run_id.key, row.run_label), page.nextCursor)

private def modelJoins : IO Unit := do
  let requiredRun ← parse "existing run" (Ref.parse (T := BenchmarkRun) "1")
  let missingRun ← parse "missing run" (Ref.parse (T := BenchmarkRun) "999")
  let tables := [Table.of BenchSchema BenchmarkRun, Table.of BenchSchema RankedBenchmark]
  scenario BenchSchema "view-joins" do
    discard <| command tables "seed join views" (fun () => "ok") seedJoin
      (seedJoin.withResources seedJoin.Requirements.infer)
    let read := fun label (params : BenchmarkCard.Params) =>
      query tables label showJoin (BenchmarkCard.query params)
        (BenchmarkCard.query.withResources BenchmarkCard.query.Requirements.infer params)
    let first ← read "joined projection first page" { bucket := hostileTag }
    let firstCursor : Option PageCursor := some ⟨some (.integer 3), "1"⟩
    check (first == reprStr (#[(("1", "first", "1", "run a") : String × String × String × String)],
      firstCursor)) first
    let second ← read "joined projection resumes across a tie" { bucket := hostileTag, cursor := firstCursor, limit := 2 }
    check (second == reprStr (#[(("2", "second", "2", "run b") : String × String × String × String),
      ("3", "third", "1", "run a")], (none : Option PageCursor))) second
    let empty ← read "joined projection filters before pagination" { bucket := "absent" }
    check (empty == reprStr ((#[] : Array (String × String × String × String)), (none : Option PageCursor))) empty
    let showOptional (page : PageResult OptionalBenchmarkCard) :=
      reprStr (page.rows.map fun row => (row.id.key, row.label, row.run_id.map (·.key), row.run_label,
        row.run_score), page.nextCursor)
    let readOptional := fun label (params : OptionalBenchmarkCard.Params) =>
      query tables label showOptional (OptionalBenchmarkCard.query params)
        (OptionalBenchmarkCard.query.withResources OptionalBenchmarkCard.query.Requirements.infer params)
    let left ← readOptional "left join keeps base row with NULL FK" { bucket := hostileTag }
    let cursor : Option PageCursor := some ⟨some (.integer 3), "2"⟩
    let expectedRows : Array (String × String × Option String × Option String × Option Nat) :=
      #[("1", "first", some "1", some "run a", some 11), ("2", "second", none, none, none)]
    check (left == reprStr (expectedRows, cursor)) left
    let resumed ← readOptional "left join resumes into a matched row with NULL score"
      { bucket := hostileTag, cursor }
    let expectedRows : Array (String × String × Option String × Option String × Option Nat) :=
      #[("3", "third", some "2", some "run b", none)]
    check (resumed == reprStr (expectedRows, (none : Option PageCursor))) resumed
    let missing ← command tables "reject dangling optional FK" (fun () => "ok")
      (insertMissingRun requiredRun missingRun)
      (insertMissingRun.withResources insertMissingRun.Requirements.infer requiredRun missingRun)
    check (missing == "fault:storage.missing_reference") missing

structure NativeRun where
  label : String
  score : Option Nat
  internalNotes : String
  deriving LeanDb.Entity

structure NativeReading where
  runId : LeanDb.Id NativeRun
  optionalRunId : Option (LeanDb.Id NativeRun)
  bucket : String
  rank : Nat
  label : String
  internalNotes : String
  deriving LeanDb.Entity

instance : LeanDb.Indexes NativeReading := ⟨#[{ columns := #["bucket", "rank"] }]⟩

schema% NativeBenchSchema := NativeRun, NativeReading

view% NativeBenchmarkCard from NativeReading where
  fields := [run.label, label, run.id]
  join := [run : NativeRun on runId]
  filterBy := [bucket : String]
  orderBy := [rank]
  defaultOrder := .desc .rank
  page := .cursor (defaultLimit := 1, maxLimit := 3)
  requireIndex := true

view% NativeOptionalCard from NativeReading where
  join := [run : NativeRun on optionalRunId]
  fields := [run.score, label, run.label]
  filterBy := [bucket : String]
  orderBy := [rank]
  defaultOrder := .desc .rank
  page := .cursor (defaultLimit := 2, maxLimit := 2)
  requireIndex := true

/-- error: view%: expected a declared schema foreign key -/
#guard_msgs in
view% UndeclaredFk from NativeReading where
  join := [run : NativeRun on rank]
  fields := [run.label]
  orderBy := [rank]
  defaultOrder := .asc .rank
  page := .cursor (defaultLimit := 1, maxLimit := 2)

private def nativeJoins : IO Unit := do
  let run := LeanDb.withDb ":memory:" (LeanDb.IsSchema.specs NativeBenchSchema) do
    let a ← LeanDb.insert NativeRun ⟨"run a", none, "target internals a"⟩
    let b ← LeanDb.insert NativeRun ⟨"run b", some 11, "target internals b"⟩
    discard <| LeanDb.insert NativeReading ⟨a.id, none, hostileTag, 3, "low", "base notes"⟩
    discard <| LeanDb.insert NativeReading ⟨b.id, some a.id, hostileTag, 5, "high", "base notes"⟩
    discard <| LeanDb.insert NativeReading ⟨a.id, none, "other", 9, "unrelated", "base notes"⟩
    let params : NativeBenchmarkCard.Params := { bucket := hostileTag }
    let .ok plan := NativeBenchmarkCard.plan (s := NativeBenchSchema) params | fail "native join plan"
    let (sqlite, sqliteArgs) := plan.render .sqlite
    let (pg, pgArgs) := plan.render .postgres
    let sqlStart := "SELECT base.\"label\", base.\"rank\", base.\"id\", target.\"label\", target.\"id\""
    let joined := " FROM \"native_reading\" AS base INNER JOIN \"native_run\" AS target ON base.\"runId\" = target.id"
    let whereSql := " WHERE base.\"bucket\" = "
    let orderSql := " ORDER BY base.\"rank\" DESC NULLS LAST, base.id DESC LIMIT "
    check (sqlite == sqlStart ++ joined ++ whereSql ++ "?" ++ orderSql ++ "?") sqlite
    check (pg == sqlStart ++ joined ++ whereSql ++ "$1" ++ orderSql ++ "$2") pg
    let binds : Array LeanDb.Col := #[.text hostileTag, .int 2]
    check (sqliteArgs == binds && pgArgs == binds) "joined filter and lookahead must be bound"
    let snapshot ← LeanDb.DbState.load (s := NativeBenchSchema)
    let first := NativeBenchmarkCard.query (s := NativeBenchSchema) params
    let .ok (.ok page) ← LeanDb.Read.run first | fail "native join failed"
    let .ok meaning := LeanDb.Read.denote first snapshot | fail "join denotation failed"
    check (meaning == page) "native join Read.denote parity"
    check (page.rows == #[⟨"run b", "high", b.id⟩] &&
      page.nextCursor == some ⟨some (.integer 5), "2"⟩) "joined projection uses the base cursor"
    let next := { params with cursor := page.nextCursor }
    let .ok seek := NativeBenchmarkCard.plan (s := NativeBenchSchema) next | fail "join seek plan"
    let (seekSql, seekArgs) := seek.render .postgres
    check (seekSql.contains "(base.\"rank\", base.id) < ($2, $3)" &&
      seekArgs == #[.text hostileTag, .int 5, .int 2, .int 2]) "joined cursor seeks on qualified base keys"
    let .ok (.ok resumed) ← LeanDb.Read.run (NativeBenchmarkCard.query (s := NativeBenchSchema) next)
      | fail "native joined resume"
    check (resumed.rows == #[⟨"run a", "low", a.id⟩] && resumed.nextCursor.isNone) "joined resume page"
    let params : NativeOptionalCard.Params := { bucket := hostileTag }
    let .ok plan := NativeOptionalCard.plan (s := NativeBenchSchema) params | fail "native left join plan"
    let (sqlite, sqliteArgs) := plan.render .sqlite
    let (pg, pgArgs) := plan.render .postgres
    let selected := "SELECT base.\"label\", base.\"rank\", base.\"id\", target.\"score\", target.\"label\", target.\"id\""
    let joined := " FROM \"native_reading\" AS base LEFT JOIN \"native_run\" AS target ON base.\"optionalRunId\" = target.id"
    check (sqlite == selected ++ joined ++ whereSql ++ "?" ++ orderSql ++ "?") sqlite
    check (pg == selected ++ joined ++ whereSql ++ "$1" ++ orderSql ++ "$2") pg
    check (sqliteArgs == #[.text hostileTag, .int 3] && pgArgs == sqliteArgs)
      "left join uses parameterized filter and lookahead"
    let read := NativeOptionalCard.query (s := NativeBenchSchema) params
    let .ok (.ok page) ← LeanDb.Read.run read | fail "native left join failed"
    let .ok meaning := LeanDb.Read.denote read snapshot | fail "left join denotation failed"
    check (meaning == page && page.rows == #[⟨none, "high", some "run a"⟩, ⟨none, "low", none⟩] &&
      page.nextCursor.isNone) "left join distinguishes NULL score from a missing target"
  if let .error err ← run then throw (IO.userError err.message)

def run : IO Unit := do
  runSingleTable
  modelJoins
  nativeJoins
  IO.println "Foreign-key view projections PASS"

end TestsModel.Views
