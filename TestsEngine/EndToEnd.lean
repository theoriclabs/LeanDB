import TestsEngine.TypedPred

/-! JSON derived from the schema (M5), and end-to-end tests against SQLite. -/

open LeanDb

/-! ## JSON, derived from the schema (M5) -/

private def parseJ (str : String) : IO Lean.Json :=
  match Lean.Json.parse str with
  | .ok j => pure j
  | .error e => throw <| IO.userError s!"FAIL: json parse: {e}"

def testJson : IO Unit := do
  let b : Stored Book := ⟨⟨7⟩, ⟨"T", ⟨3⟩, none⟩⟩
  check ((rowJson Book b).compress == "{\"author\":3,\"id\":7,\"rating\":null,\"title\":\"T\"}")
    s!"row JSON shape, got {(rowJson Book b).compress}"
  let j ← parseJ "{\"title\":\"T2\",\"author\":3}"
  let full := rowOfJson Book j
  check (full.toOption.map (fun bk => bk.title == "T2" && bk.rating == none) == some true)
    "rowOfJson decodes with missing nullable as none"
  let merged := rowMergeJson Book b.val j
  check (merged.toOption.map (fun bk => bk.title == "T2" && bk.author == b.val.author) == some true)
    "rowMergeJson overlays only present fields"
  check ((rowOfJson Book (← parseJ "{\"author\":3}")).isOk == false)
    "missing required field must fail"
  check ((rowOfJson Draft (← parseJ "null")).isOk == false)
    "insert input must be an object even when every field has a default"
  check ((rowOfJson Draft (← parseJ "{\"title\":\"t\",\"scroe\":9}")).isOk == false)
    "insert must reject unknown fields instead of silently taking a default"
  check ((rowMergeJson Book b.val (← parseJ "{\"titel\":\"typo\"}")).isOk == false)
    "update must reject unknown fields instead of silently doing nothing"
  let bogus := rowMergeJson Todo ⟨"x", .backlog⟩ (← parseJ "{\"status\":\"bogus\"}")
  match bogus with
  | .error (.decode "todo" "status" _) => pure ()
  | _ => throw <| IO.userError "FAIL: closed world must reject bogus via JSON"

/-! ## End-to-end against SQLite -/

private def dbPath : System.FilePath := ".lake" / "leandb_test.sqlite"

private def freshDb : IO Unit := do
  if ← dbPath.pathExists then IO.FS.removeFile dbPath

def expectOk (r : Except DbError α) (context : String) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw <| IO.userError s!"FAIL: {context}: {e}"

def expectErr (r : Except DbError α) (code : String) (context : String) : IO Unit :=
  match r with
  | .ok _ => throw <| IO.userError s!"FAIL: {context}: expected [{code}], got success"
  | .error e =>
      unless e.code == code do
        throw <| IO.userError s!"FAIL: {context}: expected [{code}], got {e}"

open NamedTables in
def testExplicitTableNames : IO Unit := do
  check (Entity.tableName A.Snapshot == "workspace_snapshot") "explicit parent table name"
  check (Entity.tableName B.Snapshot == "session_snapshot") "same short entity names coexist"
  check (((Entity.columns B.Snapshot)[0]!).fkTable == some "workspace_snapshot")
    "references use the explicit table name"
  let specs := Entity.specs A.Snapshot ++ Entity.specs B.Snapshot
  check (specs.any (·.name == "workspace_snapshot_entries")) "child table uses explicit parent name"
  let path : System.FilePath := ".lake" / "leandb_test_table_names.sqlite"
  if ← path.pathExists then IO.FS.removeFile path
  discard <| expectOk (← withDb path specs do
    let parent ← insert A.Snapshot ⟨"workspace", [⟨"entry"⟩]⟩
    discard <| insert B.Snapshot ⟨parent.ref⟩
    let rows ← select [B.Snapshot, A.Snapshot]
      (fun (b, a) => b.val.workspace == a.ref) .preserve
    unless rows.map (fun (_, a) => (a.val.title, a.val.entries.map (·.value))) ==
        #[("workspace", ["entry"])] do
      throw (.sqlite "explicit table names: parent, child and join roundtrip"))
    "named table storage"


private def seed : DbM (Stored Author × Stored Author × Stored Book) := do
  let ada ← insert Author ⟨"Ada", 36⟩
  let alan ← insert Author ⟨"Alan", 41⟩
  let book ← insert Book ⟨"On Computable Numbers", alan.ref, some 4.5⟩
  discard <| insert Book ⟨"Notes on the Analytical Engine", ada.ref, none⟩
  return (ada, alan, book)

def testEndToEnd : IO Unit := do
  freshDb
  let r ← withDb dbPath schema do
    let (ada, alan, _) ← seed
    -- get
    let got ← get ada.id
    check' (got.map (·.val.name) == some "Ada") "get returns the row"
    -- single-table select: dependent type is Stored Author
    let adults ← select [Author] (fun a => a.val.age ≥ 40) (.key (·.val.name))
    check' (adults.map (·.val.name) == #["Alan"]) "typed where' filters"
    -- join: Rows [Book, Author] = Stored Book × Stored Author
    let byAuthor ← select [Book, Author]
      (fun (b, a) => b.val.author == a.ref)
      (.key fun (b, _) => b.val.title)
    check' (byAuthor.map (fun (b, a) => ((b.val.title.take 5).toString, a.val.name))
      == #[("Notes", "Ada"), ("On Co", "Alan")]) "equi-join via Ref equality"
    -- differential: the planned path must equal the unplanned reference
    let key := fun (r : Stored Book × Stored Author) => (r.1.id.toInt64, r.2.id.toInt64)
    let pred := fun (r : Stored Book × Stored Author) =>
      r.1.val.author == r.2.ref && r.2.val.age ≥ 40 && r.1.val.rating != none
    let planned ← select [Book, Author] pred (.key fun (b, _) => b.val.title)
    let unplanned ← selectUnplanned [Book, Author] pred (.key fun (b, _) => b.val.title)
    check' (planned.map key == unplanned.map key && planned.size == 1)
      "differential: planned select equals the reference"
    -- CAS update
    let alan' ← update alan { alan.val with age := 42 }
    check' (alan'.val.age == 42) "update applies"
    return (ada, alan)
  let (ada, alan) ← expectOk r "seed + queries"
  -- stale CAS: 'alan' still holds age 41 but the row now says 42
  expectErr (← withDb dbPath schema do discard <| update alan { alan.val with name := "A." })
    "stale" "CAS with stale snapshot"
  -- FK RESTRICT: alan is referenced by a book
  expectErr (← withDb dbPath schema do delete alan.id) "restricted" "delete referenced author"
  -- dangling Ref: inserting/updating toward a nonexistent row is
  -- missing_ref, not "referenced by other rows"
  expectErr (← withDb dbPath schema do discard <| insert Book ⟨"Ghost", ⟨99999⟩, none⟩)
    "missing_ref" "insert with dangling Ref"
  expectErr (← withDb dbPath schema do
      let books ← select [Book] (fun _ => true)
      match books[0]? with
      | some b => discard <| update b { b.val with author := ⟨99999⟩ }
      | none => throw (.sqlite "no book to update"))
    "missing_ref" "update to dangling Ref"
  -- delete of unreferenced row after removing its book, then notFound on re-delete
  let r ← withDb dbPath schema do
    let books ← select [Book] (fun b => b.val.author == ada.ref)
    for b in books do delete b.id
    delete ada.id
  discard <| expectOk r "cascade-by-hand delete"
  expectErr (← withDb dbPath schema do delete ada.id) "not_found" "double delete"
  -- reopen: fingerprint accepted, data persisted
  let names ← withDb dbPath schema do
    return (← select [Author] (fun _ => true) (.key (·.val.name))).map (·.val.name)
  check ((← expectOk names "reopen") == #["Alan"]) "persistence across open"
  -- fingerprint mismatch: same file, different schema
  expectErr (← withDb dbPath [Entity.spec Author] (pure ())) "schema_mismatch"
    "drifted schema must refuse to open"
where
  check' (condition : Bool) (message : String) : DbM Unit :=
    unless condition do throw (.sqlite s!"FAIL: {message}")

private def taskDbPath : System.FilePath := ".lake" / "leandb_test_tasks.sqlite"

private def testClosedEndToEnd : IO Unit := do
  if ← taskDbPath.pathExists then IO.FS.removeFile taskDbPath
  let r ← withDb taskDbPath [Entity.spec Todo] do
    discard <| insert Todo ⟨"write plan", .done⟩
    discard <| insert Todo ⟨"build engine", .inProgress⟩
    discard <| insert Todo ⟨"ship", .backlog⟩
    select [Todo] (fun t => t.val.status == .inProgress)
  let active ← expectOk r "closed-enum filter"
  check (active.map (·.val.title) == #["build engine"]) "match on closed world filters"
  -- the file itself refuses vocabulary violations (CHECK), even via raw SQL
  let db ← SQLite.open taskDbPath
  let raw : IO Unit := db.exec "INSERT INTO todo (title, status) VALUES ('rogue', 'cancelled')"
  match ← raw.toBaseIO with
  | .ok _ => throw <| IO.userError "FAIL: CHECK should reject unknown variant"
  | .error e =>
      match e with
      | .otherError 19 details =>
          check ((details.toLower.splitOn "check constraint").length == 2)
            s!"raw insert rejected by CHECK, got: {details}"
      | e => throw <| IO.userError s!"FAIL: expected constraint error 19, got: {e}"

private def dietDbPath : System.FilePath := ".lake" / "leandb_test_diet.sqlite"

/-- Differential: the parameter-split plans must agree with the unplanned
    reference for every diet, and with the hand-written expectation. -/
def testParamSplitEndToEnd : IO Unit := do
  if ← dietDbPath.pathExists then IO.FS.removeFile dietDbPath
  let r ← withDb dietDbPath [Entity.spec Ingredient] do
    discard <| insert Ingredient ⟨"pork", .meat⟩
    discard <| insert Ingredient ⟨"salmon", .fish⟩
    discard <| insert Ingredient ⟨"tofu", .plant⟩
    discard <| insert Ingredient ⟨"lentils", .plant⟩
    let byName : SortBy (Stored Ingredient) := .key (·.val.name)
    let names (rows : Array (Stored Ingredient)) := rows.map (·.val.name)
    for d in ClosedEnum.all (α := Diet) do
      let allowed := fun (i : Stored Ingredient) => d.allows i.val.kind
      let planned ← select [Ingredient] allowed byName
      let reference ← selectUnplanned [Ingredient] allowed byName
      unless names planned == names reference do
        throw (.sqlite s!"FAIL: derived allows ({repr d}): planned {names planned} vs reference {names reference}")
      let forbidden := fun (i : Stored Ingredient) => !(d.allows i.val.kind)
      let plannedF ← select [Ingredient] forbidden byName
      let referenceF ← selectUnplanned [Ingredient] forbidden byName
      unless names plannedF == names referenceF do
        throw (.sqlite s!"FAIL: negated allows ({repr d}): planned {names plannedF} vs reference {names referenceF}")
      let paramFirst := fun (i : Stored Ingredient) => d.allowsParamFirst i.val.kind
      let plannedP ← select [Ingredient] paramFirst byName
      let referenceP ← selectUnplanned [Ingredient] paramFirst byName
      unless names plannedP == names referenceP do
        throw (.sqlite s!"FAIL: param-first allows ({repr d}): planned {names plannedP} vs reference {names referenceP}")
    let vegetarian ← select [Ingredient] (fun i => Diet.vegetarian.allows i.val.kind) byName
    let pescatarian ← select [Ingredient] (fun i => Diet.pescatarian.allows i.val.kind) byName
    let omnivore ← select [Ingredient] (fun i => Diet.omnivore.allows i.val.kind) byName
    return (names vegetarian, names pescatarian, names omnivore)
  let (veg, pesc, omni) ← expectOk r "diet queries"
  check (veg == #["lentils", "tofu"]) s!"vegetarian sees plants only, got {veg}"
  check (pesc == #["lentils", "salmon", "tofu"]) s!"pescatarian adds fish, got {pesc}"
  check (omni == #["lentils", "pork", "salmon", "tofu"]) s!"omnivore sees everything, got {omni}"

private def quantDbPath : System.FilePath := ".lake" / "leandb_test_quant.sqlite"

/-- LEP-0004 end to end: `selectP` over a SQLite file — the per-table path
    (a quantifier on table 0 rides the aliased single-table fetch), the
    joined path, and the re-check restoring what `approx` widened — each
    against the two-fetch computation and against `selectUnplanned` over
    the same snapshot. -/
def testQuantifiersEndToEnd : IO Unit := do
  if ← quantDbPath.pathExists then IO.FS.removeFile quantDbPath
  let r ← withDb quantDbPath schema do
    let ada ← insert Author ⟨"Ada", 36⟩
    let alan ← insert Author ⟨"Alan", 41⟩
    discard <| insert Author ⟨"Grace", 29⟩
    discard <| insert Book ⟨"On Computable Numbers", alan.ref, some 4.5⟩
    discard <| insert Book ⟨"Notes on the Analytical Engine", ada.ref, none⟩
    discard <| insert Book ⟨"Unrated", alan.ref, none⟩
    let byName : SortBy (Stored Author) := .key (·.val.name)
    let names (rows : Array (Stored Author)) := rows.map (·.val.name)
    -- the two-fetch computation
    let allAuthors ← fetchAll Author
    let allBooks ← fetchAll Book
    let twoFetch (ok : Stored Book → Bool) : Array String :=
      (allAuthors.filter fun a => allBooks.all fun b => b.val.author != a.ref || ok b).map (·.val.name)
    -- forall, pushed whole: NOT EXISTS on the single-table fetch
    let allRated ← selectP [Author] allRatedP byName
    unless names allRated == #["Grace"] && names allRated == twoFetch (·.val.rating.isSome) do
      throw (.sqlite s!"FAIL: selectP forall: {names allRated}")
    let unrated ← selectP [Author] unratedP byName
    unless names unrated == #["Ada", "Alan"] do
      throw (.sqlite s!"FAIL: selectP exists: {names unrated}")
    -- an opaque body: SQL returns everyone, the re-check restores the answer
    let even ← selectP [Author] evenTitlesP byName
    unless names even == #["Ada", "Grace"]
        && names even == twoFetch (·.val.title.length % 2 == 0) do
      throw (.sqlite s!"FAIL: selectP with an opaque body: {names even}")
    let snap ← evenTitlesP.snapshot
    let reference ← selectUnplanned [Author] (evenTitlesP.denote snap) byName
    unless names even == names reference do
      throw (.sqlite s!"FAIL: differential over the same snapshot: {names even} vs {names reference}")
    -- the joined path: books whose author has another unrated book
    let other : Pred [Book, Author] :=
      .and (.eq2 (.here Book.Field.author) .eq (.there .id))
        (Pred.exists (.there .id) (.here Book.Field.author)
          (.and (.isNull (.here Book.Field.rating)) (.eq2 .id .ne (.there .id))))
    let joined ← selectP [Book, Author] other (.key fun (b, _) => b.val.title)
    let joinedRef ← selectUnplanned [Book, Author] (other.denote (← other.snapshot))
      (.key fun (b, _) => b.val.title)
    let titles := joined.map fun (b, a) => (b.val.title, a.val.name)
    unless titles == #[("On Computable Numbers", "Alan")]
        && titles == joinedRef.map (fun (b, a) => (b.val.title, a.val.name)) do
      throw (.sqlite s!"FAIL: joined selectP with a quantifier: {titles}")
    -- the log shows the quantifier and the residual
    let entries ← readLog 10
    let details := entries.map fun e => (e.getObjValAs? String "detail").toOption.getD ""
    unless details.any (fun d => d.startsWith "author | pushed: NOT EXISTS (SELECT 1 FROM \"book\" AS s0"
        && (d.splitOn "residual conjuncts: 0").length == 2) do
      throw (.sqlite s!"FAIL: log lacks the NOT EXISTS plan: {details}")
    unless details.any (fun d => (d.splitOn "AND 0), residual conjuncts: 1").length == 2) do
      throw (.sqlite s!"FAIL: log lacks the widened plan with residual 1: {details}")
  discard <| expectOk r "quantifier queries"
