import TicketsModel

/-! Tests for the tickets model: the same programs run in memory and on SQLite and must give the
same answers. A ticket stored with a `v1` description (written before acceptance criteria
existed) still reads through `latest`; new tickets are stored as `v2`. -/

open LeanDb.Model TicketsModel

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw <| IO.userError s!"FAIL: {message}"

private def parse {α} (label : String) : Ontology.Validation α → IO α
  | .ok value => pure value
  | .error errors => throw <| IO.userError s!"FAIL: {label}: {errors.first.code}"

private def legacy : DescriptionV1 := ⟨"Printer on floor 2 jams"⟩
private def login : Description := ⟨"Login **times out** after 30s", ["login succeeds within 2s"]⟩
private def search : Description := ⟨"Search ignores accents", ["`café` finds `cafe`"]⟩

/-- A ticket as the binary before `v2` stored it: its description is a `v1` value. -/
private def historical (reporter : Ref User) (title : Title) : Ticket :=
  { title, status := .backlog, priority := .low, reporter, assignee := none,
    description := .v1 legacy }

/-- The answers a scenario must produce on every backend. -/
structure Answers where
  queue : List String
  legacy : Option Description
  current : Option Description
  missingAssign : Bool
  deriving BEq, Repr

private def expected : Answers where
  queue := ["Login times out", "Search ignores accents"]
  legacy := some ⟨legacy.text, []⟩
  current := some login
  missingAssign := false

/-! ## In memory -/

private def run {α} (label : String) (program : DB α) (store : Memory.Store) : IO (α × Memory.Store) :=
  match Memory.run program store with
  | .ok result => pure result
  | .error fault => throw <| IO.userError s!"FAIL: memory {label}: {fault.code}"

private def memory (ada grace : Name) (adaEmail graceEmail : Email) (titles : Title × Title × Title) :
    IO Answers := do
  let (.ok adaRef, store) ← run "register" (register ada adaEmail) {} | throw <| IO.userError "FAIL: register"
  let (.ok graceRef, store) ← run "register" (register grace graceEmail) store | throw <| IO.userError "FAIL: register"
  let (duplicate, store) ← run "register" (register grace graceEmail) store
  check (duplicate matches .error .byEmail) "memory: the unique email is a conflict value"
  -- A historical ticket, as the binary before `v2` stored it.
  let (printer, store) ← run "legacy" (Ticket.insert (historical graceRef titles.1)) store
  let (loginRef, store) ← run "open" (openTicket graceRef titles.2.1 .urgent login) store
  let (searchRef, store) ← run "open" (openTicket adaRef titles.2.2 .normal search) store
  let (_, store) ← run "assign" (assign searchRef adaRef) store
  let (_, store) ← run "assign" (assign loginRef adaRef) store
  let missing ← parse "ref" (Ref.parse (T := Ticket) "99")
  let (missingAssign, store) ← run "assign" (assign missing adaRef) store
  let (queue, _) ← run "queue" (queueOf adaRef) store
  let (old, _) ← run "describe" (describe printer) store
  let (current, _) ← run "describe" (describe loginRef) store
  return { queue, legacy := old, current, missingAssign }

/-! ## On SQLite -/

private def command {α} (label : String) (program : {σ : Type} → Program Storage .command σ α) :
    LeanDb.Db α := do
  match ← LeanDb.Native.runCommand (s := TicketsSchema) program with
  | .ok (.ok value) => pure value
  | _ => throw (.sqlite s!"FAIL: SQLite {label}")

private def query {α} (label : String) (program : Program Storage .query Unit α) : LeanDb.Db α := do
  match ← LeanDb.Native.runQuery (s := TicketsSchema) program with
  | .ok (.ok value) => pure value
  | _ => throw (.sqlite s!"FAIL: SQLite {label}")

private def sqlite (ada grace : Name) (adaEmail graceEmail : Email) (titles : Title × Title × Title) :
    IO Answers := do
  IO.FS.createDirAll ".lake"
  let path : System.FilePath := ".lake" / s!"tickets_model_{← IO.monoNanosNow}.sqlite"
  let result ← LeanDb.withDb path (LeanDb.IsSchema.specs TicketsSchema) do
    let .ok adaRef ← command "register" (register.withResources register.Requirements.infer ada adaEmail)
      | throw (.sqlite "FAIL: register")
    let .ok graceRef ← command "register" (register.withResources register.Requirements.infer grace graceEmail)
      | throw (.sqlite "FAIL: register")
    let duplicate ← command "register" (register.withResources register.Requirements.infer grace graceEmail)
    unless duplicate matches .error .byEmail do throw (.sqlite "FAIL: SQLite unique email")
    -- The historical `v1` ticket, written through the native engine as the old binary did.
    discard <| LeanDb.insert Ticket (historical graceRef titles.1)
    let .ok printer := LeanDb.Native.idToRef (T := Ticket) ⟨1⟩ | throw (.sqlite "FAIL: ref")
    let loginRef ← command "open" (openTicket.withResources openTicket.Requirements.infer graceRef titles.2.1 .urgent login)
    let searchRef ← command "open" (openTicket.withResources openTicket.Requirements.infer adaRef titles.2.2 .normal search)
    discard <| command "assign" (assign.withResources assign.Requirements.infer searchRef adaRef)
    discard <| command "assign" (assign.withResources assign.Requirements.infer loginRef adaRef)
    let .ok missing := Ref.parse (T := Ticket) "99" | throw (.sqlite "FAIL: ref")
    let missingAssign ← command "assign" (assign.withResources assign.Requirements.infer missing adaRef)
    let queue ← query "queue" (queueOf.withResources queueOf.Requirements.infer adaRef)
    let old ← query "describe" (describe.withResources describe.Requirements.infer printer)
    let current ← query "describe" (describe.withResources describe.Requirements.infer loginRef)
    -- The description column is JSON TEXT with the versioned shape.
    let column := (LeanDb.Entity.spec Ticket).columns.toList.find? (·.name == "description")
    unless column.any (fun c => c.sqlType == .text && c.shape.any (·.startsWith "versioned:v1=")) do
      throw (.sqlite "FAIL: the description column's shape")
    return { queue, legacy := old, current, missingAssign : Answers }
  match result with
  | .ok answers => pure answers
  | .error e => throw <| IO.userError e.message

def main : IO UInt32 := do
  let ada ← parse "name" (Name.parse "Ada")
  let grace ← parse "name" (Name.parse "Grace")
  let adaEmail ← parse "email" (Email.parse "ada@example.test")
  let graceEmail ← parse "email" (Email.parse "grace@example.test")
  let titles := (← parse "title" (Title.parse "Printer jams"), ← parse "title" (Title.parse "Login times out"),
    ← parse "title" (Title.parse "Search ignores accents"))
  let inMemory ← memory ada grace adaEmail graceEmail titles
  check (inMemory == expected) s!"memory answers: {repr inMemory}"
  let onSqlite ← sqlite ada grace adaEmail graceEmail titles
  check (onSqlite == expected) s!"SQLite answers: {repr onSqlite}"
  IO.println s!"tickets-model: memory and SQLite agree; v1 descriptions read through latest; shape {VersionedStorage.shape StoredDescription}"
  IO.println "all tickets-model tests passed"
  return 0
