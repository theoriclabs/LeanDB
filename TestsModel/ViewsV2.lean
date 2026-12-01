import TestsModel.ViewsV2Types
import TestsModel.Twin

/-! `view%` v2 (THE-281): the golden views of the DDD v2 spec (`spec/Views.lean`) over its
schema (`spec/Schema.lean`): multi-leg joins, renames, derived columns, static `where`,
`principal`, `.cursor`/`.byId`/`.byKey` pages, `count`, real non-unique `index`es,
`partition%` storage, and pruning parity. Every read runs in memory, on SQLite (and its pure
meaning), and on PostgreSQL when `LEANDB_PG_URL` is set. -/

namespace TestsModel.ViewsV2

open LeanDb.Model

inductive Hardware where
  | H200 | B200 | B300 | GB300
  deriving Domain, BEq

inductive KernelDsl where
  | cuda | triton | ptx | cute
  deriving Domain, BEq

inductive KernelFamily where
  | rmsnorm | gemm | attention | other
  deriving Domain, BEq

inductive KernelOrigin where
  | inRepo | kernelbench | liger | community
  deriving Domain, BEq

inductive BenchmarkEvidence where
  | exactBytes | allclose | archivedTiming
  deriving Domain, BEq

inductive RunStatus where
  | verified | simOnly | refused | compileFailed
  deriving Domain, BEq

/-- Stand-in for the spec's versioned profiler output (LDB-2 owns `deriving Versioned`). -/
structure ProfileOutput where
  status : String
  cycles : Nat
  deriving Domain, BEq

/-- Signed simulator error against silicon, in percent with two decimals (`-4.30`). -/
def pctError (actual simulated : Option (ScaledInt 3)) : Option (ScaledInt 2) := do
  let bps ← (← simulated).basisPoints (← actual)
  (ScaledInt.ofRaw bps).toOption

partition% Benchmarks as "benchmarks" (published := .readOnly)
partition% AppData as "app"

namespace Benchmarks

structure Kernel where
  slug : String
  title : String
  dsl : KernelDsl
  family : KernelFamily
  origin : KernelOrigin
  dtype : String
  upstreamRepo : String
  sourceUrl : String
  sourceCode : String
  defaultManifest : String
  publishOnWeb : Bool
  playgroundEnabled : Bool
  deriving Entity
constraint Kernel.bySlug : unique slug
index Kernel.byPublished    : (publishOnWeb, slug)
index Kernel.byFamily       : (publishOnWeb, family, slug)
index Kernel.byOrigin       : (publishOnWeb, origin, slug)
index Kernel.byFamilyOrigin : (publishOnWeb, family, origin, slug)

structure BenchmarkCampaign where
  campaignKey : String
  hardware : Hardware
  simulatorSha : String
  sourceSha256 : String
  reproCommand : Option String
  deriving Entity
constraint BenchmarkCampaign.byKey : unique campaignKey

structure KernelRun where
  runKey : String
  kernel : Ref Kernel
  campaign : Ref BenchmarkCampaign
  hardware : Hardware
  shapeLabel : String
  actualNs : Option (ScaledInt 3)
  simulatedNs : Option (ScaledInt 3)
  /-- Sort key only. Displays use the derived, never-stale `errorPct`. -/
  absErrorBps : Option (ScaledInt 2)
  evidence : Option BenchmarkEvidence
  status : RunStatus
  profile : Option ProfileOutput
  publishOnWeb : Bool
  isLatest : Bool
  deriving Entity
constraint KernelRun.byKey : unique runKey
index KernelRun.byError     : (hardware, publishOnWeb, isLatest, status, absErrorBps)
index KernelRun.byActual    : (hardware, publishOnWeb, isLatest, status, actualNs)
index KernelRun.bySimulated : (hardware, publishOnWeb, isLatest, status, simulatedNs)
index KernelRun.byKernel    : (kernel, publishOnWeb, isLatest, hardware)

end Benchmarks

namespace AppData

structure UserRun where
  owner : Subject
  hardware : Hardware
  dsl : KernelDsl
  manifest : String
  source : String
  output : ProfileOutput
  createdAt : Time
  /-- A cross-partition reference into the read-only partition (allowed). -/
  seed : Option (Ref Benchmarks.Kernel)
  deriving Entity
index UserRun.byOwner : (owner, createdAt)

structure TosAcceptance where
  owner : Subject
  version : String
  acceptedAt : Time
  deriving Entity
constraint TosAcceptance.byOwnerVersion : unique (owner, version)

end AppData

open Benchmarks AppData

/-! ## The golden views (`spec/Views.lean`) -/

view% VerifiedBenchmarks from KernelRun where
  join := [k : Kernel on kernel]
  fields := [id, hardware, shapeLabel, actualNs, simulatedNs, evidence,
             slug := k.slug, title := k.title, family := k.family, dtype := k.dtype]
  derived := [errorPct := pctError actualNs simulatedNs]
  where := [publishOnWeb == true, isLatest == true, status == .verified]
  filterBy := [hardware : Hardware]
  orderBy := [absErrorBps, actualNs, simulatedNs]
  defaultOrder := .asc .absErrorBps
  page := .cursor (defaultLimit := 40, maxLimit := 100, count := true)
  requireIndex := true

view% KernelCatalog from Kernel where
  fields := [slug, title, family, origin, dsl, dtype, upstreamRepo, playgroundEnabled]
  where := [publishOnWeb == true]
  filterBy := [family : Option KernelFamily, origin : Option KernelOrigin]
  orderBy := [slug]
  defaultOrder := .asc .slug
  page := .cursor (defaultLimit := 40, maxLimit := 100)
  requireIndex := true

view% KernelDetail from KernelRun where
  join := [k : Kernel on kernel, c : BenchmarkCampaign on campaign]
  fields := [runKey, hardware, shapeLabel, actualNs, simulatedNs, evidence, status, profile,
             title := k.title, sourceUrl := k.sourceUrl,
             simulatorSha := c.simulatorSha, reproCommand := c.reproCommand]
  derived := [errorPct := pctError actualNs simulatedNs]
  where := [publishOnWeb == true, isLatest == true]
  filterBy := [kernel : Ref Kernel]
  orderBy := [hardware]
  defaultOrder := .asc .hardware
  page := .cursor (defaultLimit := 12, maxLimit := 48)
  requireIndex := true

/-- Published open-source/benchmark kernel source is public. -/
view% PlaygroundSeed from Kernel where
  fields := [slug, title, dsl, sourceCode, defaultManifest]
  where := [publishOnWeb == true, playgroundEnabled == true]
  page := .byKey bySlug

/-- Principal-scoped: another owner's row reads as `none`, exactly like a missing row. -/
view% SavedUserRun from UserRun where
  fields := [id, hardware, dsl, manifest, source, output, createdAt]
  principal := owner
  page := .byId

/-! ## Pruned twins: the same read sets with `prune := true` -/

view% VerifiedBenchmarksPruned from KernelRun where
  join := [k : Kernel on kernel]
  fields := [id, hardware, shapeLabel, actualNs, simulatedNs, evidence,
             slug := k.slug, title := k.title, family := k.family, dtype := k.dtype]
  derived := [errorPct := pctError actualNs simulatedNs]
  where := [publishOnWeb == true, isLatest == true, status == .verified]
  filterBy := [hardware : Hardware]
  orderBy := [absErrorBps, actualNs, simulatedNs]
  defaultOrder := .asc .absErrorBps
  page := .cursor (defaultLimit := 40, maxLimit := 100, count := true)
  requireIndex := true
  prune := true

view% KernelCatalogPruned from Kernel where
  fields := [slug, title, family, origin, dsl, dtype, upstreamRepo, playgroundEnabled]
  where := [publishOnWeb == true]
  filterBy := [family : Option KernelFamily, origin : Option KernelOrigin]
  orderBy := [slug]
  defaultOrder := .asc .slug
  page := .cursor (defaultLimit := 40, maxLimit := 100)
  requireIndex := true
  prune := true

view% KernelDetailPruned from KernelRun where
  join := [k : Kernel on kernel, c : BenchmarkCampaign on campaign]
  fields := [runKey, hardware, shapeLabel, actualNs, simulatedNs, evidence, status, profile,
             title := k.title, sourceUrl := k.sourceUrl,
             simulatorSha := c.simulatorSha, reproCommand := c.reproCommand]
  derived := [errorPct := pctError actualNs simulatedNs]
  where := [publishOnWeb == true, isLatest == true]
  filterBy := [kernel : Ref Kernel]
  orderBy := [hardware]
  defaultOrder := .asc .hardware
  page := .cursor (defaultLimit := 12, maxLimit := 48)
  requireIndex := true
  prune := true

view% PlaygroundSeedPruned from Kernel where
  fields := [slug, title, dsl, sourceCode, defaultManifest]
  where := [publishOnWeb == true, playgroundEnabled == true]
  page := .byKey bySlug
  prune := true

view% SavedUserRunPruned from UserRun where
  fields := [id, hardware, dsl, manifest, source, output, createdAt]
  principal := owner
  page := .byId
  prune := true

/-- A LEFT JOIN projecting only the target identity: `prune := true` drops the join and reads
    the key column; a derived column over a projected joined name; a derived input that is a
    base column read but not projected. -/
view% MyRuns from UserRun where
  join := [s : Kernel on seed]
  fields := [id, hardware, seedId := s.id]
  derived := [hasSeed := seedId.isSome, sourceBytes := source.utf8ByteSize]
  principal := owner
  orderBy := [createdAt]
  defaultOrder := .desc .createdAt
  page := .cursor (defaultLimit := 2, maxLimit := 10, count := true)
  requireIndex := true

view% MyRunsPruned from UserRun where
  join := [s : Kernel on seed]
  fields := [id, hardware, seedId := s.id]
  derived := [hasSeed := seedId.isSome, sourceBytes := source.utf8ByteSize]
  principal := owner
  orderBy := [createdAt]
  defaultOrder := .desc .createdAt
  page := .cursor (defaultLimit := 2, maxLimit := 10, count := true)
  requireIndex := true
  prune := true

/-- A LEFT JOIN projecting a target column keeps the join under `prune := true`. -/
view% MySeeds from UserRun where
  join := [s : Kernel on seed]
  fields := [id, seedTitle := s.title]
  principal := owner
  orderBy := [createdAt]
  defaultOrder := .asc .createdAt
  page := .cursor (defaultLimit := 5, maxLimit := 10)
  requireIndex := true
  prune := true

native_schema% AppSchema := Kernel, BenchmarkCampaign, KernelRun, UserRun, TosAcceptance

derive_requirements VerifiedBenchmarks.query, KernelCatalog.query, KernelDetail.query,
  PlaygroundSeed.query, SavedUserRun.query, VerifiedBenchmarksPruned.query, KernelCatalogPruned.query,
  KernelDetailPruned.query, PlaygroundSeedPruned.query, SavedUserRunPruned.query,
  MyRuns.query, MyRunsPruned.query, MySeeds.query

/-! ## Declarations: generated shapes, indexes, partitions -/

-- The generated declarations are ordinary and typed as the spec states.
example : VerifiedBenchmarks.Params → Query (PageResult VerifiedBenchmarks) := VerifiedBenchmarks.query
example : SavedUserRun.Key → Query (Option SavedUserRun) := SavedUserRun.query (Subject.ofDigest "x")
example : PlaygroundSeed.Key → Query (Option PlaygroundSeed) := PlaygroundSeed.query
example (params : KernelCatalog.Params) : KernelCatalog.query params = (KernelCatalog.plan params).run := rfl
example : PagedParams VerifiedBenchmarks.Params VerifiedBenchmarks.OrderField := inferInstance
example (row : VerifiedBenchmarks) : Option (ScaledInt 2) := row.errorPct
example (row : MyRuns) : Option (Ref Kernel) := row.seedId
example (key : PlaygroundSeed.Key) : String := key.slug

-- Real non-unique indexes: DDL and fingerprint, merged with the unique ones in one instance.
#guard (LeanDb.Indexes.indexes KernelRun).map (fun ix => (ix.unique, ix.columns)) ==
  #[(true, #["runKey"]),
    (false, #["hardware", "publishOnWeb", "isLatest", "status", "absErrorBps"]),
    (false, #["hardware", "publishOnWeb", "isLatest", "status", "actualNs"]),
    (false, #["hardware", "publishOnWeb", "isLatest", "status", "simulatedNs"]),
    (false, #["kernel", "publishOnWeb", "isLatest", "hardware"])]
#guard (LeanDb.Entity.spec Kernel).indexes.size == 5
#guard (LeanDb.Entity.spec UserRun).indexes.map (·.name) == #[some "ix_app_user_run_byOwner"]
#guard (LeanDb.IsSchema.specs AppSchema).any fun table =>
  table.name == "benchmarks_kernel_run" && table.indexes.any (·.name == some "ix_benchmarks_kernel_run_byKernel")

-- Partitions: SQLite table prefixes, PostgreSQL schemas, read-only evidence.
#guard LeanDb.Entity.tableName Kernel == "benchmarks_kernel"
#guard LeanDb.Entity.tableName KernelRun == "benchmarks_kernel_run"
#guard LeanDb.Entity.tableName UserRun == "app_user_run"
#guard ((LeanDb.Entity.columns UserRun).find? (·.name == "seed")).bind (·.fkTable) == some "benchmarks_kernel"
#guard EntityPartition.partition (T := Kernel) == { name := "benchmarks", readOnly := true }
#guard EntityPartition.partition (T := TosAcceptance) == { name := "app", readOnly := false }
#guard AppSchema.partitionSchemas.lookup "benchmarks_kernel_run" == some "benchmarks"
#guard AppSchema.partitionSchemas.lookup "app_tos_acceptance" == some "app"

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some benchmarks := LeanDb.Model.Deriving.partitionOf? env ``KernelRun
    | throwError "KernelRun has no partition"
  unless benchmarks.name == "benchmarks" && benchmarks.readOnly do throwError "benchmarks partition metadata"
  unless LeanDb.Model.Deriving.isPartitionNamespace env `TestsModel.ViewsV2.AppData do
    throwError "AppData is a partition namespace"
  unless (LeanDb.Model.Deriving.partitionOf? env ``Hardware).isNone do throwError "Hardware is unpartitioned"

-- Storage-request metadata names every entity a view reads (publication ETags/SSE).
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let info ← getConstInfo ``KernelDetail.query
  let inlined ← LeanDb.Model.Requirements.inline LeanDb.Model.Requirements.storageTargets info.value!
  let nodes ← LeanDb.Model.Requirements.storageNodes inlined
  let some node := nodes.find? (·.kind == "viewPage") | throwError "KernelDetail lowers to viewPage"
  unless node.entity == (``KernelRun).toString &&
      node.joined == [(``Kernel).toString, (``BenchmarkCampaign).toString] do
    throwError "unexpected view node {repr node}"

/-! ## Compile-time rules -/

/-- error: view%: the principal column owner is never projected -/
#guard_msgs in
view% LeakyOwnerField from UserRun where
  fields := [id, owner]
  principal := owner
  page := .byId

/-- error: view%: field owner requires a Wire instance for Subject -/
#guard_msgs in
view% LeakyOwner from UserRun where
  fields := [id, owner]
  page := .byId

/-- error: view%: field owner requires a Wire instance for Subject -/
#guard_msgs in
view% LeakyDerived from UserRun where
  fields := [id]
  derived := [who := owner]
  page := .byId

/-- error: view%: duplicate projected field title -/
#guard_msgs in
view% DuplicateField from KernelRun where
  join := [k : Kernel on kernel]
  fields := [shapeLabel, title := k.title, title := k.slug]
  page := .byId

/-- error: view%: TestsModel.ViewsV2.Benchmarks.Kernel has no unique constraint byTitle (declare `constraint TestsModel.ViewsV2.Benchmarks.Kernel.byTitle : unique …`) -/
#guard_msgs in
view% BadKey from Kernel where
  fields := [slug]
  page := .byKey byTitle

/-- error: view%: filterBy is rejected for .byId/.byKey pages -/
#guard_msgs in
view% FilteredLookup from Kernel where
  fields := [slug]
  filterBy := [family : KernelFamily]
  page := .byId

/-- error: view%: expected an unqualified field name -/
#guard_msgs in
view% JoinedWhere from KernelRun where
  join := [k : Kernel on kernel]
  fields := [runKey, k.title]
  where := [k.publishOnWeb == true]
  page := .byId

/-- error: view%: missing index prefixes for TestsModel.ViewsV2.Benchmarks.KernelRun: (publishOnWeb, isLatest, status, hardware, shapeLabel) -/
#guard_msgs in
view% UnindexedOrder from KernelRun where
  fields := [runKey]
  where := [publishOnWeb == true, isLatest == true, status == .verified]
  filterBy := [hardware : Hardware]
  orderBy := [shapeLabel]
  defaultOrder := .asc .shapeLabel
  page := .cursor (defaultLimit := 1, maxLimit := 2)
  requireIndex := true

partial def nativeOnly (text : String) : Nat :=
  if text.isEmpty then 0 else nativeOnly (text.drop 1).toString

/-- error: view%: derived bad is not LeanJS-portable: TestsModel.ViewsV2.nativeOnly is partial or opaque -/
#guard_msgs in
view% NonPortable from Kernel where
  fields := [slug]
  derived := [bad := nativeOnly slug]
  page := .byId

/-! ## Portable scalars and cursors (LeanJS) -/

#guard match SqlScalar.encode true with | .ok (some (.integer 1)) => true | _ => false
#guard match SqlScalar.encode false with | .ok (some (.integer 0)) => true | _ => false
#guard match (ScaledInt.ofRaw (decimals := 3) Ontology.int64Min) with
  | .ok value => match SqlScalar.encode value with
    | .ok (some (.integer raw)) => raw == Ontology.int64Min
    | _ => false
  | .error _ => false

private def textCursor : PageCursor := ⟨some (.text "hé .🎮"), "42"⟩
#guard textCursor.toToken == "v2.42.t.104-233-32-46-127918"
#guard (PageCursor.ofToken textCursor.toToken).toOption == some textCursor
#guard textCursor.toTokenV1 == "v1.42.t.68c3a9202ef09f8e ae".replace " " ""
#guard (PageCursor.ofToken textCursor.toTokenV1).toOption == some textCursor
#guard (PageCursor.ofToken "v2.42.t.").toOption == some ⟨some (.text ""), "42"⟩
#guard (PageCursor.ofToken "v2.9.i.-5").toOption == some ⟨some (.integer (-5)), "9"⟩
#guard (PageCursor.ofToken "v1.9.n").toOption == some ⟨none, "9"⟩
#guard (PageCursor.ofToken "v2.9.t.0104").isOk == false
#guard (PageCursor.ofToken "v2.9.t.55296").isOk == false
#guard (PageCursor.ofToken "v2.9.t.0").isOk == false
#guard (PageCursor.ofToken "v3.9.n").isOk == false

/-! ## Runtime: every backend, every page kind, pruning parity -/

private def ns (raw : Int) : Option (ScaledInt 3) := (ScaledInt.ofRaw raw).toOption
private def bps (raw : Int) : Option (ScaledInt 2) := (ScaledInt.ofRaw raw).toOption

private def kernelOf (slug title : String) (family : KernelFamily) (origin : KernelOrigin)
    (published playground : Bool) : Kernel :=
  { slug, title, dsl := .triton, family, origin, dtype := "bf16", upstreamRepo := "repo/" ++ slug,
    sourceUrl := "https://kernels.example/" ++ slug, sourceCode := "def " ++ slug ++ "(): pass",
    defaultManifest := "{\"grid\": 1}", publishOnWeb := published, playgroundEnabled := playground }

private def runOf (runKey : String) (kernel : Ref Kernel) (campaign : Ref BenchmarkCampaign)
    (hardware : Hardware) (shapeLabel : String) (actual simulated : Option (ScaledInt 3))
    (absError : Option (ScaledInt 2)) (status : RunStatus) (published latest : Bool) : KernelRun :=
  { runKey, kernel, campaign, hardware, shapeLabel, actualNs := actual, simulatedNs := simulated,
    absErrorBps := absError, evidence := some .exactBytes, status,
    profile := some { status := "ok", cycles := 7 }, publishOnWeb := published, isLatest := latest }

private def alice : Subject := Subject.ofDigest "digest:alice"
private def bob : Subject := Subject.ofDigest "digest:bob"

/-- Seeding writes the read-only partition: an unpublished `DB` program may. -/
private def seed (t1 t2 t3 : Time) : DB Unit := do
  let .ok k1 ← Kernel.insert (kernelOf "rmsnorm-a" "RMSNorm A" .rmsnorm .liger true true) | return
  let .ok k2 ← Kernel.insert (kernelOf "gemm-b" "GEMM B" .gemm .kernelbench true false) | return
  let .ok k3 ← Kernel.insert (kernelOf "attn-c" "Attention C" .attention .community false true) | return
  let .ok k4 ← Kernel.insert (kernelOf "rmsnorm-d" "RMSNorm D" .rmsnorm .kernelbench true true) | return
  let .ok h200 ← BenchmarkCampaign.insert
    { campaignKey := "h200-2026", hardware := .H200, simulatorSha := "sha-h200", sourceSha256 := "s1",
      reproCommand := some "make h200" } | return
  let .ok b200 ← BenchmarkCampaign.insert
    { campaignKey := "b200-2026", hardware := .B200, simulatorSha := "sha-b200", sourceSha256 := "s2",
      reproCommand := none } | return
  let runs := [
    runOf "r1" k1 h200 .H200 "4096" (ns 1000000) (ns 1043000) (bps 430) .verified true true,
    runOf "r2" k2 h200 .H200 "8192" (ns 2000000) (ns 1900000) (bps 500) .verified true true,
    runOf "r3" k4 h200 .H200 "1024" (ns 500000) (ns 501000) (bps 20) .verified true true,
    runOf "r4" k1 h200 .H200 "stale" (ns 1000000) (ns 1200000) (bps 2000) .verified true false,
    runOf "r5" k2 h200 .H200 "sim-only" (ns 3000000) (ns 3100000) (bps 333) .simOnly true true,
    runOf "r6" k1 b200 .B200 "4096" (ns 800000) none none .verified true true,
    runOf "r7" k3 b200 .B200 "hidden" (ns 1) (ns 2) (bps 1) .verified false true,
    runOf "r8" k1 h200 .H200 "no-actual" none (ns 1000) none .verified true true]
  for run in runs do discard <| KernelRun.insert run
  let output : ProfileOutput := { status := "verified", cycles := 1200 }
  discard <| UserRun.insert
    { owner := alice, hardware := .H200, dsl := .triton, manifest := "{}",
      source := "αβγ", output, createdAt := t1, seed := some k1 }
  discard <| UserRun.insert
    { owner := bob, hardware := .B200, dsl := .cuda, manifest := "{}",
      source := "bob", output, createdAt := t2, seed := none }
  discard <| UserRun.insert
    { owner := alice, hardware := .B300, dsl := .cute, manifest := "{}",
      source := "later", output, createdAt := t3, seed := none }
  discard <| TosAcceptance.insert { owner := alice, version := "2026-11", acceptedAt := t1 }

derive_requirements seed, VerifiedBenchmarks.Plan.run

open LeanDb.Native (storageResources)

private def json [Ontology.Wire α] (value : α) : String := (Ontology.Wire.codec.encode value).compress

/-- `"field":{"tag":"some","value":<value>}`, an optional field's wire form. -/
private def some' (field value : String) : String :=
  "\"" ++ field ++ "\":{\"tag\":\"some\",\"value\":" ++ value ++ "}"

private def none' (field : String) : String := "\"" ++ field ++ "\":{\"tag\":\"none\"}"

/-- The PostgreSQL statement every view request of a program lowers to. -/
private def requestSql : {A : Type} → StorageRequest (storageResources AppSchema) Unit .query A → Option String
  | _, @StorageRequest.viewPage _ _ _ _ _ _ _ storage projection joins filters order limit cursor =>
    letI := storage.entity
    match LeanDb.Native.ModelQuery.page order limit cursor with
    | .error _ => none
    | .ok window => match LeanDb.Native.ModelQuery.viewRead projection joins filters (.window window) with
      | .ok read => some (read.render .postgres).1
      | .error _ => none
  | _, @StorageRequest.viewOne _ _ _ _ _ _ inst storage projection joins id filters =>
    letI := inst
    letI := storage.entity
    match id.mapM LeanDb.Native.refToId with
    | .error _ => none
    | .ok rowId => match LeanDb.Native.ModelQuery.viewRead projection joins filters (.first (rowId.map (·.toInt64))) with
      | .ok read => some (read.render .postgres).1
      | .error _ => none
  | _, _ => none

private def programSql : {A : Type} → Program (storageResources AppSchema) .query Unit A → List String
  | _, .pure _ => []
  | _, .request req => (requestSql req).toList
  | _, .bind value _ => programSql value

private def tables : List (Table AppSchema) :=
  [Table.of AppSchema Kernel, Table.of AppSchema BenchmarkCampaign, Table.of AppSchema KernelRun,
   Table.of AppSchema UserRun, Table.of AppSchema TosAcceptance]

private def ref (T : Type) [Ontology.HasTypeId T] (key : String) : IO (Ref T) :=
  parse s!"ref {key}" (Ref.parse (T := T) key)

private def scenarios : IO Unit := do
  let t1 ← parse "t1" (Instant.ofEpochSeconds 1764460800)
  let t2 ← parse "t2" (Instant.ofEpochSeconds 1764464400)
  let t3 ← parse "t3" (Instant.ofEpochSeconds 1764468000)
  let k1 ← ref Kernel "1"
  let u1 ← ref UserRun "1"
  let missing ← ref UserRun "99"
  scenario AppSchema "views-v2" do
    let seeded ← command tables "seed benchmarks (read-only partition) and app data" (fun () => "ok")
      (seed t1 t2 t3) (seed.withResources seed.Requirements.infer t1 t2 t3)
    check (seeded == "ok") seeded
    -- VerifiedBenchmarks: one join, renames, derived, static where, count, keyset resume.
    let verified := fun label (params : VerifiedBenchmarks.Params) =>
      query tables label json (VerifiedBenchmarks.query params)
        (VerifiedBenchmarks.query.withResources VerifiedBenchmarks.query.Requirements.infer params)
    let verifiedPruned := fun label (params : VerifiedBenchmarksPruned.Params) =>
      query tables label json (VerifiedBenchmarksPruned.query params)
        (VerifiedBenchmarksPruned.query.withResources VerifiedBenchmarksPruned.query.Requirements.infer params)
    let all ← verified "verified H200" { hardware := .H200 }
    let expectedAll := "\"slug\":\"rmsnorm-d\""
    check (all.contains expectedAll && all.contains (some' "totalCount" "4") &&
      all.contains (some' "errorPct" "\"20\"") && all.contains (some' "errorPct" "\"-500\"") &&
      !all.contains "stale" && !all.contains "sim-only" && !all.contains "publishOnWeb") all
    let first ← verified "verified first page" { hardware := .H200, limit := 2 }
    check (first.contains (some' "nextCursor" "\"v2.1.i.430\"") && first.contains (some' "totalCount" "4") &&
      first.contains "1024" && first.contains "\"4096\"" && !first.contains "8192") first
    let rest ← verified "verified resume" { hardware := .H200, limit := 2, cursor := some ⟨some (.integer 430), "1"⟩ }
    check (rest.contains "8192" && rest.contains "no-actual" && rest.contains (none' "nextCursor") &&
      rest.contains (none' "errorPct")) rest
    let byActual ← verified "verified by actual desc" { hardware := .H200, order := .actualNs, dir := .desc }
    check ((byActual.splitOn "\"shapeLabel\"").length == 5) byActual
    let b200 ← verified "verified B200" { hardware := .B200 }
    check (b200.contains "\"shapeLabel\":\"4096\"" && b200.contains (some' "totalCount" "1")) b200
    for (label, params) in [("default", ({ hardware := .H200 } : VerifiedBenchmarks.Params)),
        ("page", { hardware := .H200, limit := 2 }),
        ("resume", { hardware := .H200, limit := 2, cursor := some ⟨some (.integer 430), "1"⟩ }),
        ("desc", { hardware := .H200, order := .simulatedNs, dir := .desc, limit := 3 })] do
      let full ← verified s!"verified {label}" params
      let order : VerifiedBenchmarksPruned.OrderField := match params.order with
        | .absErrorBps => .absErrorBps
        | .actualNs => .actualNs
        | .simulatedNs => .simulatedNs
      let pruned ← verifiedPruned s!"verified {label} pruned"
        { hardware := params.hardware, order, dir := params.dir, limit := params.limit,
          cursor := params.cursor }
      check (full == pruned) s!"pruning parity (VerifiedBenchmarks {label}): {full} vs {pruned}"
    -- Composable plans refine declared filters only.
    let refined ← query tables "plan refinement" json
      ((VerifiedBenchmarks.plan { hardware := .H200 }).where (.hardware .B200)).run
      (VerifiedBenchmarks.Plan.run.withResources VerifiedBenchmarks.Plan.run.Requirements.infer
        ((VerifiedBenchmarks.plan { hardware := .H200 }).where (.hardware .B200)))
    check (refined.contains "\"rows\":[]" && refined.contains (some' "totalCount" "0")) refined
    let reordered ← query tables "plan reorder" json
      ((VerifiedBenchmarks.plan { hardware := .H200 }).orderBy .actualNs .desc).run
      (VerifiedBenchmarks.Plan.run.withResources VerifiedBenchmarks.Plan.run.Requirements.infer
        ((VerifiedBenchmarks.plan { hardware := .H200 }).orderBy .actualNs .desc))
    check (reordered == byActual) reordered
    -- KernelCatalog: optional filters over the static `where`.
    let catalog := fun label (params : KernelCatalog.Params) => do
      let full ← query tables label json (KernelCatalog.query params)
        (KernelCatalog.query.withResources KernelCatalog.query.Requirements.infer params)
      let twin : KernelCatalogPruned.Params :=
        { family := params.family, origin := params.origin, limit := params.limit, dir := params.dir,
          cursor := params.cursor }
      let pruned ← query tables (label ++ " pruned") json (KernelCatalogPruned.query twin)
        (KernelCatalogPruned.query.withResources KernelCatalogPruned.query.Requirements.infer twin)
      check (full == pruned) s!"pruning parity (KernelCatalog {label})"
      return full
    let published ← catalog "catalog" {}
    check ((published.splitOn "\"slug\"").length == 4 && !published.contains "attn-c" &&
      (published.splitOn "gemm-b")[0]!.length < (published.splitOn "rmsnorm-a")[0]!.length) published
    let rmsnorm ← catalog "catalog rmsnorm" { family := some .rmsnorm }
    check ((rmsnorm.splitOn "\"slug\"").length == 3 && !rmsnorm.contains "gemm-b") rmsnorm
    let both ← catalog "catalog rmsnorm kernelbench" { family := some .rmsnorm, origin := some .kernelbench }
    check ((both.splitOn "\"slug\"").length == 2 && both.contains "rmsnorm-d") both
    let paged ← catalog "catalog page" { limit := 1, dir := .desc }
    check (paged.contains "rmsnorm-d" && paged.contains "v2.4.t.") paged
    -- KernelDetail: two INNER JOIN legs.
    let detail ← query tables "detail" json (KernelDetail.query { kernel := k1 })
      (KernelDetail.query.withResources KernelDetail.query.Requirements.infer { kernel := k1 })
    let detailPruned ← query tables "detail pruned" json (KernelDetailPruned.query { kernel := k1 })
      (KernelDetailPruned.query.withResources KernelDetailPruned.query.Requirements.infer { kernel := k1 })
    check (detail == detailPruned) "pruning parity (KernelDetail)"
    check (detail.contains "sha-b200" && detail.contains (some' "reproCommand" "\"make h200\"") &&
      detail.contains "\"title\":\"RMSNorm A\"" && !detail.contains "stale" &&
      (detail.splitOn "sha-b200")[0]!.length < (detail.splitOn "sha-h200")[0]!.length &&
      (detail.splitOn "\"runKey\"").length == 4) detail
    -- PlaygroundSeed: `.byKey` on a declared unique constraint; `where` hides rows as `none`.
    for (slug, visible) in [("rmsnorm-a", true), ("gemm-b", false), ("attn-c", false), ("absent", false)] do
      let found ← query tables s!"seed {slug}" json (PlaygroundSeed.query { slug })
        (PlaygroundSeed.query.withResources PlaygroundSeed.query.Requirements.infer { slug })
      let pruned ← query tables s!"seed {slug} pruned" json (PlaygroundSeedPruned.query { slug })
        (PlaygroundSeedPruned.query.withResources PlaygroundSeedPruned.query.Requirements.infer { slug })
      check (found == pruned) s!"pruning parity (PlaygroundSeed {slug})"
      check (found.startsWith "{\"tag\":\"some\"" == visible && (!visible || found.contains "def rmsnorm-a")) found
    -- SavedUserRun: `.byId` under `principal := owner`; another owner reads `none`.
    for (who, owner, id, visible) in [("alice", alice, u1, true), ("bob", bob, u1, false),
        ("alice missing", alice, missing, false)] do
      let found ← query tables s!"saved run {who}" json (SavedUserRun.query owner { id })
        (SavedUserRun.query.withResources SavedUserRun.query.Requirements.infer owner { id })
      let pruned ← query tables s!"saved run {who} pruned" json (SavedUserRunPruned.query owner { id })
        (SavedUserRunPruned.query.withResources SavedUserRunPruned.query.Requirements.infer owner { id })
      check (found == pruned) s!"pruning parity (SavedUserRun {who})"
      check (found.startsWith "{\"tag\":\"some\"" == visible && !found.contains "digest") found
    -- Principal-scoped cursor views, LEFT JOINs, derived inputs; a dropped LEFT JOIN under prune.
    let mine ← query tables "my runs" json (MyRuns.query alice {})
      (MyRuns.query.withResources MyRuns.query.Requirements.infer alice {})
    let minePruned ← query tables "my runs pruned" json (MyRunsPruned.query alice {})
      (MyRunsPruned.query.withResources MyRunsPruned.query.Requirements.infer alice {})
    check (mine == minePruned) s!"pruning parity (MyRuns): {mine} vs {minePruned}"
    check (mine.contains (some' "seedId" "1") && mine.contains "\"hasSeed\":false" &&
      mine.contains "\"sourceBytes\":5" && mine.contains (some' "totalCount" "2") && !mine.contains "B200") mine
    let seeds ← query tables "my seeds" json (MySeeds.query alice {})
      (MySeeds.query.withResources MySeeds.query.Requirements.infer alice {})
    check (seeds.contains (some' "seedTitle" "\"RMSNorm A\"") && seeds.contains (none' "seedTitle")) seeds
  -- SQL lowering (the PostgreSQL dialect): pruning drops columns and a LEFT JOIN, never a
  -- predicate, the window or the joins that can drop rows.
  let sqlOf := fun {A : Type} (program : Program (storageResources AppSchema) .query Unit A) =>
    programSql program
  let [verifiedSql] := sqlOf (VerifiedBenchmarks.query.withResources VerifiedBenchmarks.query.Requirements.infer
      { hardware := .H200 }) | throw (IO.userError "VerifiedBenchmarks lowers to one view statement")
  let [verifiedPrunedSql] := sqlOf (VerifiedBenchmarksPruned.query.withResources
      VerifiedBenchmarksPruned.query.Requirements.infer { hardware := .H200 })
    | throw (IO.userError "VerifiedBenchmarksPruned lowers to one view statement")
  let joinSql := " FROM \"benchmarks_kernel_run\" AS base INNER JOIN \"benchmarks_kernel\" AS j0 ON base.\"kernel\" = j0.id"
  let whereSql := " WHERE base.\"publishOnWeb\" = $1 AND base.\"isLatest\" = $2 AND base.\"status\" = $3 AND base.\"hardware\" = $4"
  unless verifiedSql.contains joinSql && verifiedSql.contains whereSql &&
      verifiedPrunedSql.contains joinSql && verifiedPrunedSql.contains whereSql &&
      verifiedSql.contains "SELECT base.\"id\", base.\"hardware\"" &&
      verifiedSql.contains "base.\"publishOnWeb\", base.\"isLatest\", base.\"status\", base.\"absErrorBps\"" &&
      !verifiedPrunedSql.contains "base.\"publishOnWeb\", base.\"isLatest\"" &&
      verifiedSql.endsWith "ORDER BY base.\"absErrorBps\" ASC NULLS LAST, base.id ASC LIMIT $5" &&
      verifiedPrunedSql.endsWith "ORDER BY base.\"absErrorBps\" ASC NULLS LAST, base.id ASC LIMIT $5" &&
      verifiedPrunedSql.length < verifiedSql.length do
    throw (IO.userError s!"unexpected VerifiedBenchmarks SQL:\n{verifiedSql}\n{verifiedPrunedSql}")
  let [detailSql] := sqlOf (KernelDetail.query.withResources KernelDetail.query.Requirements.infer { kernel := k1 })
    | throw (IO.userError "KernelDetail lowers to one view statement")
  unless detailSql.contains (" INNER JOIN \"benchmarks_kernel\" AS j0 ON base.\"kernel\" = j0.id" ++
      " INNER JOIN \"benchmarks_benchmark_campaign\" AS j1 ON base.\"campaign\" = j1.id") &&
      detailSql.contains "j0.\"title\", j0.\"sourceUrl\", j1.\"simulatorSha\", j1.\"reproCommand\"" do
    throw (IO.userError s!"unexpected KernelDetail SQL: {detailSql}")
  let [mineSql] := sqlOf (MyRuns.query.withResources MyRuns.query.Requirements.infer alice {})
    | throw (IO.userError "MyRuns lowers to one view statement")
  let [minePrunedSql] := sqlOf (MyRunsPruned.query.withResources MyRunsPruned.query.Requirements.infer alice {})
    | throw (IO.userError "MyRunsPruned lowers to one view statement")
  unless mineSql.contains "LEFT JOIN \"benchmarks_kernel\" AS j0 ON base.\"seed\" = j0.id" &&
      !minePrunedSql.contains "JOIN" && minePrunedSql.contains "base" == false &&
      minePrunedSql.contains "FROM \"app_user_run\" WHERE \"owner\" = $1" do
    throw (IO.userError s!"unexpected MyRuns SQL:\n{mineSql}\n{minePrunedSql}")
  let [savedSql] := sqlOf (SavedUserRun.query.withResources SavedUserRun.query.Requirements.infer alice { id := u1 })
    | throw (IO.userError "SavedUserRun lowers to one statement")
  unless savedSql == "SELECT \"id\", \"hardware\", \"dsl\", \"manifest\", \"source\", \"output\", \"createdAt\" " ++
      "FROM \"app_user_run\" WHERE \"owner\" = $1 AND id = $2 ORDER BY id ASC LIMIT 1" do
    throw (IO.userError s!"unexpected SavedUserRun SQL: {savedSql}")
  let [seedSql] := sqlOf (PlaygroundSeed.query.withResources PlaygroundSeed.query.Requirements.infer { slug := "x" })
    | throw (IO.userError "PlaygroundSeed lowers to one statement")
  unless seedSql.contains "WHERE \"slug\" = $1 AND \"publishOnWeb\" = $2 AND \"playgroundEnabled\" = $3 ORDER BY id ASC LIMIT 1" do
    throw (IO.userError s!"unexpected PlaygroundSeed SQL: {seedSql}")

def run : IO Unit := do
  scenarios
  IO.println "view% v2: joins, derived, where, principal, byId/byKey, count, prune parity PASS"

end TestsModel.ViewsV2
