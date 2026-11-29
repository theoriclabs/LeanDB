import LeanDb.Native

namespace ModelConcurrency
open LeanDb.Model

local instance : FieldType (Option String) := ⟨.scalar, ⟨.text, false⟩⟩

/-- error: deriving Entity: field `ModelConcurrency.PlaintextCredential.password` contains plaintext `Ontology.Password`, which cannot be stored in an entity; store `Ontology.PasswordHash` instead -/
#guard_msgs in
structure PlaintextCredential where
  password : Password
  deriving Entity

private abbrev Plaintext := Password

structure NestedSecret where
  text : Option Plaintext

inductive SecretVariant where
  | empty
  | next (child : List SecretVariant)
  | text (value : NestedSecret)

/-- error: deriving Entity: field `ModelConcurrency.InvalidCredential.credential` contains plaintext `Ontology.Password`, which cannot be stored in an entity; store `Ontology.PasswordHash` instead -/
#guard_msgs in
structure InvalidCredential where
  credential : SecretVariant
  deriving Entity

structure QueueItem where
  state : Option String
  marker : Nat
  deriving Entity

native_schema% QueueSchema := QueueItem

#check_failure (show Query Unit from DB.notify "queue" "no write access")
#check_failure (show Query (List (QueueItem.Row OpScope)) from DB.lockRows (T := QueueItem) [])
#check_failure (show Query (Option (QueueItem.Row OpScope)) from DB.claimNext (T := QueueItem))
#check_failure (show Query (Option (QueueItem.Row OpScope)) from DB.claimNextWhere QueueItem.statePath none)

private def claim (missing : Ref QueueItem) : DB (List String × List (Option String)) := do
  discard <| QueueItem.insert ⟨some "finished", 1⟩
  let second ← QueueItem.insert ⟨none, 2⟩
  for index in [3:10] do discard <| QueueItem.insert ⟨some "finished", index⟩
  let tenth ← QueueItem.insert ⟨none, 10⟩
  let locks ← DB.lockRows (T := QueueItem) [tenth, second, missing, tenth]
  let first ← DB.claimNext (T := QueueItem)
  let next := DB.claimAndUpdate QueueItem.statePath none fun value => { value with state := some "claimed" }
  let claimed1 ← next
  let claimed2 ← next
  let exhausted ← next
  DB.notify "queue" "changed"
  DB.notify "queue" "changed"
  DB.notify "elsewhere" "ignored"
  DB.notify "queue" "processed"
  return (locks.map (·.id.key), [first, claimed1, claimed2, exhausted].map (Option.map (·.id.key)))

private def reject : DB Unit := do
  discard <| QueueItem.insert ⟨none, 11⟩
  DB.notify "queue" "rolled back"
  DB.notify "" "invalid channel"

private def markers : Query (List Nat) := do
  return (← QueueItem.select).map (·.marker)

derive_requirements claim, reject, markers

private def checkNotices (sub : Subscription) : IO Unit := do
  unless (← sub.tryRecv) == some ⟨"queue", "changed"⟩ &&
      (← sub.tryRecv) == some ⟨"queue", "processed"⟩ && (← sub.tryRecv).isNone do
    throw (IO.userError "notifications were missed, duplicated, or delivered out of order")

def run : IO Unit := do
  let .ok missing := Ontology.Ref.parse (T := QueueItem) "100" | throw (IO.userError "fixture ref")
  let expected := (["2", "10"], [some "1", some "2", some "10", none])
  let memoryBroker ← PubSub.new
  let memorySub ← memoryBroker.listen "queue"
  let .ok (memoryResult, store) ← Memory.runWithPubSub memoryBroker (claim missing)
    | throw (IO.userError "memory claim failed")
  unless memoryResult == expected do throw (IO.userError s!"memory claim: {repr memoryResult}")
  checkNotices memorySub
  let .error (.invalidNotification _) ← Memory.runWithPubSub memoryBroker reject store
    | throw (IO.userError "memory accepted an invalid notification")
  unless (← memorySub.recvTimeout 1).isNone do throw (IO.userError "memory published on rollback")
  memorySub.close

  let sqliteBroker ← PubSub.new
  let sqliteSub ← sqliteBroker.listen "queue"
  let nonce ← IO.monoNanosNow
  let path : System.FilePath := s!".lake/leandb_model_concurrency_{nonce}.sqlite"
  match ← LeanDb.withDb path (LeanDb.IsSchema.specs QueueSchema) do
    let claimSql := LeanDb.Native.runCommandWithPubSub (s := QueueSchema) sqliteBroker
      (claim.withResources claim.Requirements.infer missing)
    let rejectSql := LeanDb.Native.runCommandWithPubSub (s := QueueSchema) sqliteBroker
      (reject.withResources reject.Requirements.infer)
    let .ok (.ok sqliteResult) ← claimSql | throw (.sqlite "SQLite claim failed")
    unless sqliteResult == expected do throw (.sqlite s!"SQLite claim: {repr sqliteResult}")
    checkNotices sqliteSub
    let .ok (.error (.invalidNotification _)) ← rejectSql
      | throw (.sqlite "SQLite accepted an invalid notification")
    let .ok (.ok afterRollback) ← LeanDb.Native.runQuery (s := QueueSchema)
      (markers.withResources markers.Requirements.infer) | throw (.sqlite "SQLite queue read failed")
    unless afterRollback == List.range' 1 10 do throw (.sqlite "SQLite write escaped rollback")
    let .error () ← LeanDb.transaction (α := Unit) do
      let .error (.io _) ← claimSql | throw (.sqlite "SQLite accepted nested notification publication")
      return .abort ()
      | throw (.sqlite "nested transaction did not abort")
    unless (← sqliteSub.recvTimeout 1).isNone do throw (.sqlite "SQLite published on rollback")
  with
  | .ok () => pure ()
  | .error fault => throw (IO.userError fault.message)
  sqliteSub.close
  IO.FS.removeFile path
  IO.println "model concurrency: numeric locks, null-safe claims, and transactional notifications PASS"

end ModelConcurrency
