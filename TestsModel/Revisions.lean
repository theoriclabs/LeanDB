import LeanDb.Native

namespace TestsModel.Revisions
open LeanDb.Model

structure Sample where
  label : String
  amount : ScaledInt 3
  deriving Entity

constraint Sample.byLabel : unique label
deriving instance Changes (except := [label]) for Sample

structure Child where
  sample : Ref Sample
  deriving Entity

constraint Child.deleteWithSample : cascade sample

native_schema% RevisionSchema := Sample, Child

abbrev Snapshot := Nat × Nat × List (String × Int) × Nat

def snapshot : Query Snapshot := do
  let samples ← Sample.select
  let children ← Child.select
  return (← Query.entityRevision Sample, ← Query.entityRevision Child,
    samples.map fun row => (row.label, row.amount.raw), children.length)

def sampleEntity : String := Invalidation.entityName Sample
def childEntity : String := Invalidation.entityName Child

def seed : DB Bool := do
  for (label, raw) in [("ten", 10), ("min", -9223372036854775808), ("two", 2),
      ("max", 9223372036854775807), ("minus", -2)] do
    let .ok amount := ScaledInt.ofRaw raw | return false
    let .ok parent ← Sample.insert ⟨label, amount⟩ | return false
    if label == "ten" then discard <| Child.insert ⟨parent⟩
  return true

inductive Edit where
  | noop | patch | update | claim | reject | remove
  deriving Repr

def edit (step : Edit) : DB Bool := do
  let some first ← Sample.findBy "ten" | return false
  match step with
  | .noop =>
    let same ← Sample.update first ⟨first.label, first.amount⟩
    let conflict ← Sample.insert ⟨first.label, first.amount⟩
    let missing ← DB.claimNextWhere Sample.labelPath "absent"
    let locked ← DB.lockRows (T := Sample) [first.id]
    return same.isOk && conflict.isOk == false && missing.isNone && locked.length == 1
  | .patch =>
    let .ok amount := ScaledInt.ofRaw 20 | return false
    Sample.patch first { amount }
    return true
  | .update =>
    let .ok amount := ScaledInt.ofRaw 30 | return false
    return (← Sample.update first ⟨first.label, amount⟩).isOk
  | .claim =>
    return (← DB.claimNext (T := Sample)).isSome &&
      (← DB.claimNextWhere Sample.labelPath "ten").isSome
  | .reject =>
    Sample.delete first
    DB.notify "" "abort"
    return false
  | .remove =>
    Sample.delete first
    return true

/-- Concurrent PostgreSQL test commands take opposite entity write orders. The
    inserted children share a pre-existing parent without modifying it. -/
def insertPair (label : String) (childFirst : Bool) : DB Bool := do
  let some parent ← Sample.findBy "min" | return false
  let .ok amount := ScaledInt.ofRaw 1 | return false
  if childFirst then discard <| Child.insert ⟨parent.id⟩
  let result ← Sample.insert ⟨label, amount⟩
  unless childFirst do discard <| Child.insert ⟨parent.id⟩
  return result.isOk

derive_requirements snapshot, seed, edit, insertPair

def initialRows : List (String × Int) :=
  [("ten", 10), ("min", -9223372036854775808), ("two", 2),
    ("max", 9223372036854775807), ("minus", -2)]

def sortedRaw : List Int := [-9223372036854775808, -2, 2, 10, 9223372036854775807]

def scenarios : List (Edit × Snapshot × List (String × Nat)) := [
  (.noop, (1, 1, initialRows, 1), []),
  (.patch, (2, 1, ("ten", 20) :: initialRows.drop 1, 1), [(sampleEntity, 2)]),
  (.update, (3, 1, ("ten", 30) :: initialRows.drop 1, 1), [(sampleEntity, 3)]),
  (.claim, (4, 1, ("ten", 30) :: initialRows.drop 1, 1), [(sampleEntity, 4)]),
  (.reject, (4, 1, ("ten", 30) :: initialRows.drop 1, 1), []),
  (.remove, (5, 2, initialRows.drop 1, 0), [(sampleEntity, 5), (childEntity, 2)])]

def expectNotice (sub : Subscription) (entity : String) (revision : Nat)
    (scope : Option String := none) (timeout : Nat := 2000) : IO Unit := do
  let some notice ← sub.recvTimeout timeout
    | throw (IO.userError s!"missing invalidation for {entity} at {revision}")
  let expected : Invalidation := { entity, revision, scope }
  let fields := Lean.Json.parse notice.payload |>.toOption.map
    (Ontology.JsonWire.object ["entity", "revision", "scope"])
  unless (Invalidation.decode notice.payload).toOption == some expected &&
      (fields.bind Except.toOption).isSome do
    throw (IO.userError s!"unexpected invalidation {notice.payload}")

private def checkNotices (sample child : Subscription) (expected : List (String × Nat)) : IO Unit := do
  for (entity, revision) in expected do
    expectNotice (if entity == sampleEntity then sample else child) entity revision none 0
  unless (← sample.tryRecv).isNone && (← child.tryRecv).isNone do
    throw (IO.userError "unexpected entity invalidation")

private def check (ok : Bool) (why : String) : IO Unit :=
  unless ok do throw (IO.userError why)

private def scaledInt : IO Unit := do
  let ofRaw := ScaledInt.ofRaw (decimals := 3)
  let values ← IO.ofExcept <| (sortedRaw.mapM ofRaw).mapError reprStr
  let wire := Ontology.Codec.canonical (α := ScaledInt 3)
  for value in values do
    check (wire.encode value == .str (toString value.raw)) "ScaledInt wire is not canonical"
    check ((wire.decode (wire.encode value)).toOption == some value) "ScaledInt wire lost precision"
    check ((LeanDb.fromCol (LeanDb.toCol value)).toOption == some value) "ScaledInt SQL round trip"
  check ((values.reverse.mergeSort (fun a b => a ≤ b)).map (·.raw) == sortedRaw) "ScaledInt order"
  for raw in [-9223372036854775809, 9223372036854775808] do
    check ((ofRaw raw).toOption.isNone && (wire.decode (.str (toString raw))).toOption.isNone)
      "ScaledInt accepted a value outside signed 64-bit range"
  check ((wire.decode (.str "-0")).toOption.isNone && (wire.decode (.str "01")).toOption.isNone)
    "ScaledInt accepted noncanonical raw units"
  check ((LeanDb.fromCol (α := ScaledInt 3) (.real 2.0)).toOption.isNone)
    "ScaledInt accepted a non-integer SQL value"
  let minimum :: _ := values | throw (IO.userError "missing minimum fixture")
  let some maximum := values.getLast? | throw (IO.userError "missing maximum fixture")
  check (maximum.diff minimum == 18446744073709551615 && minimum.abs == 9223372036854775808)
    "ScaledInt arithmetic overflowed"
  let .ok actual := ofRaw (-4) | throw (IO.userError "ScaledInt arithmetic fixture")
  let .ok baseline := ofRaw (-3) | throw (IO.userError "ScaledInt arithmetic fixture")
  let .ok zero := ofRaw 0 | throw (IO.userError "ScaledInt arithmetic fixture")
  check (actual.basisPoints baseline == some (-3333) && (actual.percentChange zero).isNone)
    "ScaledInt signed percentage arithmetic"

private def memory : IO Unit := do
  let broker ← PubSub.new
  let sub ← broker.asNotifier.listenInvalidations sampleEntity
  let child ← broker.asNotifier.listenInvalidations childEntity
  try
    let .ok (true, initial) ← Memory.runWithPubSub broker seed
      | throw (IO.userError "Memory revision seed failed")
    checkNotices sub child [(sampleEntity, 1), (childEntity, 1)]
    let mut store := initial
    for (step, expected, notices) in scenarios do
      match step, ← Memory.runWithPubSub broker (edit step) store with
      | .reject, .error (.invalidNotification _) => pure ()
      | _, .ok (true, next) => store := next
      | _, _ => throw (IO.userError s!"Memory revision command failed {repr step}")
      check ((Memory.run snapshot store).toOption.map Prod.fst == some expected) "Memory revision snapshot"
      checkNotices sub child notices
    let event := fun revision => Invalidation.encode ⟨sampleEntity, revision, none⟩
    for revision in [8, 7, 8, 9] do broker.publish (Invalidation.channel sampleEntity) (event revision)
    checkNotices sub child [(sampleEntity, 8), (sampleEntity, 9)]
  finally
    sub.close
    child.close

private def sqlite : IO Unit := IO.FS.withTempDir fun dir => do
  let path := dir / "revisions.sqlite"
  let specs := LeanDb.IsSchema.specs RevisionSchema
  let broker ← PubSub.new
  let sub ← broker.asNotifier.listenInvalidations sampleEntity
  let child ← broker.asNotifier.listenInvalidations childEntity
  let readSnapshot := LeanDb.Native.runQuery (s := RevisionSchema)
    (snapshot.withResources snapshot.Requirements.infer)
  try
    let result ← LeanDb.withDb path specs do
      let .ok (.ok (0, 0, [], 0)) ← readSnapshot | throw (.sqlite "initial revisions")
      let .ok (.ok true) ← LeanDb.Native.runCommandWithPubSub (s := RevisionSchema) broker
          (seed.withResources seed.Requirements.infer) | throw (.sqlite "SQLite revision seed failed")
      checkNotices sub child [(sampleEntity, 1), (childEntity, 1)]
      let table := LeanDb.quoteIdent (LeanDb.Entity.tableName Sample)
      let ordered ← LeanDb.untrackedSqlite fun db => do
        let stmt ← db.prepare s!"SELECT amount, typeof(amount) FROM {table} ORDER BY amount"
        let mut values := #[]
        while ← stmt.step do
          check ((← stmt.columnText 1) == "integer") "SQLite ScaledInt is not INTEGER"
          values := values.push (← stmt.columnInt64 0).toInt
        return values.toList
      check (ordered == sortedRaw) "SQLite ScaledInt did not sort numerically"
      let .error () ← LeanDb.transaction (α := Unit) do
        let .ok (.ok true) ← LeanDb.Native.runCommand (s := RevisionSchema)
            (edit.withResources edit.Requirements.infer .remove)
          | throw (.sqlite "SQLite nested revision command failed")
        let .ok (.ok (2, 2, _, 0)) ← readSnapshot
          | throw (.sqlite "SQLite revision was not visible within its own transaction")
        return .abort ()
        | throw (.sqlite "SQLite outer transaction did not abort")
      let .ok (.ok (1, 1, _, 1)) ← readSnapshot | throw (.sqlite "SQLite nested revisions escaped rollback")
      checkNotices sub child []
      for (step, expected, notices) in scenarios do
        match step, ← LeanDb.Native.runCommandWithPubSub (s := RevisionSchema) broker
            (edit.withResources edit.Requirements.infer step) with
        | .reject, .ok (.error (.invalidNotification _)) => pure ()
        | _, .ok (.ok true) => pure ()
        | _, _ => throw (.sqlite s!"SQLite revision command failed {repr step}")
        let .ok (.ok actual) ← readSnapshot | throw (.sqlite "SQLite revision read failed")
        check (actual == expected) "SQLite revision snapshot"
        checkNotices sub child notices
    discard <| IO.ofExcept (result.mapError LeanDb.DbError.message)
    let result ← LeanDb.withDb path specs readSnapshot
    let .ok (.ok (.ok (5, 2, _, 0))) := result | throw (IO.userError "SQLite revisions were not durable")
  finally
    sub.close
    child.close

def run : IO Unit := do
  scaledInt
  memory
  sqlite
  IO.println "ScaledInt and entity revisions passed on Memory and SQLite"

end TestsModel.Revisions
