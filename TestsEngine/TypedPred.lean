import TestsEngine.Plans

/-! Typed predicate IR (LEP-0002): denotation, quoted identifiers and string
predicates against SQLite, coherence of the tactic's plans, and child-table
quantifiers (LEP-0004). -/

open LeanDb

/-! ## Typed predicate IR (LEP-0002)

Plans built by hand over the fixtures, then the tactic's own: the
ill-typed plans are unrepresentable, `denote` agrees with the lambda,
`approx`/`residuals` split the residual out, `render` is pinned, and
every plan `leandb_plan` emitted above is *coherent* — its denotation is
the lambda it was reified from, opaque leaves included. -/

-- the right type, from the symbol alone
#check (Pred.Col.here Author.Field.age : Pred.Col [Author] Nat _)
-- wrong type is unrepresentable
#check_failure (Pred.Col.here Author.Field.age : Pred.Col [Author] String _)
-- wrong table is unrepresentable
#check_failure (Pred.Col.here Book.Field.title : Pred.Col [Author] _ _)
-- no `SqlOrd (Option Float)`: ordering a nullable column is unrepresentable
#check_failure (Pred.ord (Pred.Col.here Book.Field.rating) .lt (some 3.0) : Pred [Book])
-- a value of the wrong type for its column is unrepresentable
#check_failure (Pred.eq (Pred.Col.here Todo.Field.status) .eq (3 : Nat) : Pred [Todo])
-- `via`: the projection that IS the codec's encoding, proof by `rfl`…
#check (Pred.Col.via (Pred.Col.here Priced.Field.price) (·.v) (fun _ => rfl) : Pred.Col [Priced] Nat _)
-- …and the one that is not (`Span`'s codec mixes both fields): `rfl` does not close
#check_failure (Pred.Col.via (Pred.Col.here Priced.Field.span) (·.lo) (fun _ => rfl) : Pred.Col [Priced] Nat _)
-- `some` lifts a column to its `Option`, for col-vs-col through `some`
#check (Pred.Col.via (Pred.Col.here Author.Field.age) some (fun _ => rfl) : Pred.Col [Author] (Option Nat) _)
-- the theorem, elaborated
example (snap : Pred.Snapshot) (p : Pred ts) (r : Rows ts) (h : p.denote snap r = true) :
    p.approx.denote snap r = true :=
  Pred.approx_sound snap p r h

private def ada : Stored Author := ⟨⟨1⟩, ⟨"Ada", 36⟩⟩
private def alan : Stored Author := ⟨⟨2⟩, ⟨"Alan", 41⟩⟩
private def computable : Stored Book := ⟨⟨7⟩, ⟨"On Computable Numbers", alan.ref, some 4.5⟩⟩
private def notes : Stored Book := ⟨⟨8⟩, ⟨"Notes on the Analytical Engine", ada.ref, none⟩⟩
private def unrated : Stored Book := ⟨⟨9⟩, ⟨"Unrated", alan.ref, none⟩⟩
private def cheap : Stored Priced := ⟨⟨1⟩, ⟨⟨400⟩, ⟨1, 2⟩⟩⟩
private def dear : Stored Priced := ⟨⟨2⟩, ⟨⟨900⟩, ⟨1, 2⟩⟩⟩

/-- `agePlan`, by hand. -/
private def ageP : Pred [Author] := .ord (.here Author.Field.age) .ge 40
/-- `joinPlan`, by hand: `r.1.val.author == r.2.ref && r.2.val.age ≥ 40 && r.1.val.rating == none`. -/
private def joinP : Pred [Book, Author] :=
  .and (.and (.eq2 (.here Book.Field.author) .eq (.there .id))
             (.ord (.there (.here Author.Field.age)) .ge 40))
       (.eq (.here Book.Field.rating) .eq none)
/-- `itePlan`, by hand: `if age < 30 then name == "x" else age > 50`. -/
private def iteP : Pred [Author] :=
  .or (.and (.ord (.here Author.Field.age) .lt 30) (.eq (.here Author.Field.name) .eq "x"))
      (.and (.ord (.here Author.Field.age) .ge 30) (.ord (.here Author.Field.age) .gt 50))
private def oddP : Pred [Author] := .opaque fun a => a.val.age % 2 == 0

def testTypedPred : IO Unit := do
  -- denote agrees with the lambda
  let ageL := fun (a : Stored Author) => a.val.age ≥ 40
  for a in [ada, alan] do
    check (ageP.denote .empty a == ageL a) s!"ord denotes like the lambda on {a.val.name}"
  let joinL := fun (r : Stored Book × Stored Author) =>
    r.1.val.author == r.2.ref && r.2.val.age ≥ 40 && r.1.val.rating == none
  for b in [computable, notes, unrated] do
    for a in [ada, alan] do
      check (joinP.denote .empty (b, a) == joinL (b, a))
        s!"join denotes like the lambda on ({b.val.title}, {a.val.name})"
  check ((joinP.denote .empty (unrated, alan), joinP.denote .empty (computable, alan)) == (true, false))
    "join denotation is not vacuous"
  let nullP : Pred [Book] := .isNull (.here Book.Field.rating)
  check (nullP.denote .empty notes == true && nullP.denote .empty computable == false) "isNull denotes NULL"
  check (nullP.neg.denote .empty notes == false && nullP.neg.denote .empty computable == true) "neg of isNull"
  check (oddP.denote .empty ada == true && oddP.denote .empty alan == false) "opaque denotes its function"
  check (ageP.neg.denote .empty ada == true && ageP.neg.denote .empty alan == false) "neg of ord is exact"
  -- approx drops opaques; residuals counts them
  let mixed : Pred [Author] := .and ageP oddP
  check (mixed.residuals == 1 && mixed.hasOpaque) "one residual conjunct"
  check (mixed.approx.residuals == 0 && !mixed.approx.hasOpaque) "approx has no residual"
  check ((mixed.approx.renderT) == (ageP.renderT)) "approx of (pushed ∧ opaque) is the pushed side"
  check (((Pred.or ageP oddP).approx.renderT).1 == "1") "or with an opaque side widens to true"
  for a in [ada, alan] do
    check (!(mixed.denote .empty a) || mixed.approx.denote .empty a) s!"approx_sound, observed on {a.val.name}"
  -- render, pinned: these strings are what the untyped renderer produced
  check (ageP.renderT == ("t0.\"age\" >= ?", #[.int 40]))
    s!"age render, got {repr (ageP.renderT)}"
  check (joinP.renderT ==
      ("((t0.\"author\" IS t1.\"id\" AND t1.\"age\" >= ?) AND t0.\"rating\" IS ?)", #[.int 40, .null]))
    s!"join render, got {repr (joinP.renderT)}"
  check (iteP.renderT ==
      ("((t0.\"age\" < ? AND t0.\"name\" IS ?) OR (t0.\"age\" >= ? AND t0.\"age\" > ?))",
        #[.int 30, .text "x", .int 30, .int 50]))
    s!"ite render, got {repr (iteP.renderT)}"
  check (joinP.render (fun _ => "t0") ==
      ("((t0.\"author\" IS t0.\"id\" AND t0.\"age\" >= ?) AND t0.\"rating\" IS ?)", #[.int 40, .null]))
    s!"single-table render aliases every index to t0, got {repr (joinP.render (fun _ => "t0"))}"
  check ((ageP.renderT).1 == "t0.\"age\" >= ?" && (ageP.render (fun _ => "t0")).1 == "t0.\"age\" >= ?")
    "render text, pinned"
  check (mixed.describe == "pushed: t0.\"age\" >= ?, residual conjuncts: 1")
    s!"describe format, got {mixed.describe}"
  -- a column name with an embedded quote: the render must quote it the way
  -- the DDL does (`quoteIdent`), or the SQL it emits addresses nothing
  let qp : Pred [Quoted] := .eq (.here Quoted.Field.«a"b») .eq 5
  check (qp.renderT == ("t0.\"«a\"\"b»\" IS ?", #[.int 5]))
    s!"quoted-name render, got {repr (qp.renderT)}"
  check ((Entity.spec Quoted).ddl.contains "\"«a\"\"b»\" INTEGER NOT NULL")
    s!"DDL and render quote the name identically, got {(Entity.spec Quoted).ddl}"
  check (qp.render (fun _ => "t0") == qp.renderT) "quoted name under the single-table alias"
  -- plan surface
  check (joinP.hasJoin && !ageP.hasJoin) "hasJoin"
  check (joinP.tables == [0, 1] && ageP.tables == [0]) "tables"
  check (joinP.conjuncts.length == 3) "conjuncts"
  check ((joinP.forTable 1).render (fun _ => "t0") == ("t0.\"age\" >= ?", #[.int 40]))
    "forTable keeps only the conjuncts touching that table"
  check ((joinP.forTable 0).render (fun _ => "t0") == ("t0.\"rating\" IS ?", #[.null]))
    "forTable 0 keeps the rating test"
  -- value/value folds at plan build
  check ((Pred.vvOrd (ts := [Author]) (0 : Nat) .ge 1).renderT == ("0", #[]))
    "vvOrd folds 0 ≥ 1 to ff"
  check ((Pred.vvEq (ts := [Author]) Status.done .eq Status.done).renderT == ("1", #[]))
    "vvEq folds on the encoded name"
  check ((Pred.vvEq (ts := [Author]) (none : Option Nat) .eq none).renderT == ("1", #[]))
    "vvEq is null-safe (none IS none)"
  -- through a newtype projection: same column, compared on the representation
  let priceP : Pred [Priced] := .ord (.via (.here Priced.Field.price) (·.v) (fun _ => rfl)) .le 500
  check (priceP.renderT == ("t0.\"price\" <= ?", #[.int 500]))
    s!"via renders the underlying column, got {repr (priceP.renderT)}"
  check (priceP.denote .empty cheap == true && priceP.denote .empty dear == false) "via denotes through the projection"

private def quotedDbPath : System.FilePath := ".lake" / "leandb_test_quoted.sqlite"

/-- The quoted column, end to end: the DDL created the quoted identifier,
    the rendered WHERE addresses the same identifier, and SQLite agrees. -/
def testQuotedEndToEnd : IO Unit := do
  if ← quotedDbPath.pathExists then IO.FS.removeFile quotedDbPath
  let r ← withDb quotedDbPath [Entity.spec Quoted] do
    discard <| insert Quoted ⟨5⟩
    discard <| insert Quoted ⟨7⟩
    let p : Pred [Quoted] := .eq (.here Quoted.Field.«a"b») .eq 5
    return (← selectP [Quoted] p).map (·.val.«a"b»)
  match r with
  | .ok xs => check (xs == #[5]) s!"quoted column filters, got {repr xs}"
  | .error e => throw <| IO.userError s!"FAIL: quoted column e2e: {e}"

/-- Inline a plan's bound values into its SQL, test-side only: the engine
    binds, never interpolates. SQLite's LIKE optimization engages for
    bound parameters by re-preparing on bind; `EXPLAIN QUERY PLAN` only
    surfaces the index range for a literal pattern, so the index check
    inlines the very values the plan binds. -/
private def inlineBinds (sql : String) (binds : Array Col) : String :=
  let lit : Col → String
    | .text v => s!"'{v}'"
    | .int v => s!"{v}"
    | .real v => s!"{v}"
    | .null => "NULL"
  let parts := sql.splitOn "?"
  (parts.zip (binds.toList.map lit ++ [""])).foldl (init := "") fun acc (a, b) => acc ++ a ++ b

private def strPredDbPath : System.FilePath := ".lake" / "leandb_test_strpred.sqlite"

/-- The usernames a rendered `WHERE` selects from `profile`, straight from
    SQLite in id order. No Lean re-check runs, so this is what the SQL
    itself accepts — the check that a leaf is exact, not just sound. -/
private def rawUsernames (db : SQLite) (whereSql : String) (binds : Array Col) :
    IO (List String) := do
  let stmt ← db.prepare
    s!"SELECT username FROM \"profile\" AS t0 WHERE {whereSql} ORDER BY id"
  bindCols stmt 1 binds
  let mut out : List String := []
  repeat
    if ← stmt.step then out := out ++ [← stmt.columnText 0] else break
  return out

private def expectOk' (r : Except DbError α) (context : String) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw <| IO.userError s!"FAIL: {context}: {e}"

/-- Deterministic LCG for the property test. -/
private def lcg (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

/-- The acceptance plans, reified from lambdas (LDB-14). -/
private def prefixPlan : PlanFor (ts := [Profile]) (fun (u : Stored Profile) =>
    u.val.tenant == "t1" && u.val.username.startsWith "ha") := by leandb_plan
private def containsPlan : PlanFor (ts := [Profile]) (fun (u : Stored Profile) =>
    u.val.username.contains "a b") := by leandb_plan
private def icontainsPlan : PlanFor (ts := [Profile]) (fun (u : Stored Profile) =>
    (u.val.username.toLower).contains "BÜ".toLower) := by leandb_plan
private def notPrefixPlan : PlanFor (ts := [Profile]) (fun (u : Stored Profile) =>
    !(u.val.username.startsWith "ha")) := by leandb_plan

def testStringPredicates : IO Unit := do
  -- the pattern: `\`, `%` and `_` in the value are escaped for LIKE, and
  -- the wildcard `%` is appended; the result is bound, never interpolated
  check (Pred.likePattern "ha" == "ha%") "plain prefix pattern"
  check (Pred.likePattern "a%b_c\\d" == "a\\%b\\_c\\\\d%")
    s!"LIKE escaping, got {repr (Pred.likePattern "a%b_c\\d")}"
  -- the tactic reifies the three lambdas
  checkPlan prefixPlan
    "(t0.\"tenant\" IS ? AND (t0.\"username\" LIKE ? ESCAPE '\\' AND instr(t0.\"username\", ?) = 1))"
    #[.text "t1", .text "ha%", .text "ha"] 0
    "startsWith pushes as LIKE narrowed by instr, with the tenant guard"
  checkPlan containsPlan "instr(t0.\"username\", ?) > 0" #[.text "a b"] 0
    "contains pushes as a byte-exact instr"
  checkPlan icontainsPlan "instr(lower(t0.\"username\"), lower(?)) > 0" #[.text "BÜ"] 0
    "toLower.contains pushes as instr(lower(…), lower(?))"
  -- there is no negated string leaf: `neg` keeps the negation exact in
  -- Lean, as a residual
  checkPlan notPrefixPlan "1" #[] 1 "negated prefix stays residual"
  -- the plan as data (selectP's input shape) renders the same
  let p : Pred [Profile] :=
    .and (.eq (.here Profile.Field.tenant) .eq "t1")
      (.prefix (.here Profile.Field.username) "ha")
  check (p.residuals == 0 && !p.hasOpaque) "prefix is fully pushed"
  check (p.renderT ==
      ("(t0.\"tenant\" IS ? AND (t0.\"username\" LIKE ? ESCAPE '\\' AND instr(t0.\"username\", ?) = 1))",
        #[.text "t1", .text "ha%", .text "ha"]))
    s!"data-plan render, got {repr (p.renderT)}"
  -- render's negation polarity is the exact SQL negation (checked against
  -- SQLite below), and the pre-LDB-14 constructors render byte-identically
  -- to `p.neg.render`
  let t0 : Nat → String := fun _ => "t0"
  let tenantT1 : Pred [Profile] := .eq (.here Profile.Field.tenant) .eq "t1"
  check (tenantT1.render t0 0 true == tenantT1.neg.render t0) "negated eq renders as its neg"
  check ((Pred.prefix (ts := [Profile]) (.here Profile.Field.username) "ha").render t0 0 true ==
      ("(t0.\"username\" NOT LIKE ? ESCAPE '\\' OR instr(t0.\"username\", ?) != 1)",
        #[Col.text "ha%", Col.text "ha"])) "negated prefix renders the De Morgan dual"
  check ((Pred.contains (ts := [Profile]) (.here Profile.Field.username) "ab").render t0 0 true ==
      ("instr(t0.\"username\", ?) = 0", #[Col.text "ab"])) "negated contains renders instr = 0"
  check ((Pred.icontains (ts := [Profile]) (.here Profile.Field.username) "AB").render t0 0 true ==
      ("instr(lower(t0.\"username\"), lower(?)) = 0", #[Col.text "AB"])) "negated icontains"
  check ((Pred.and (ts := [Profile]) (.eq (.here Profile.Field.tenant) .eq "t1")
      (Pred.prefix (.here Profile.Field.username) "ha")).render t0 0 true ==
    ("(t0.\"tenant\" IS NOT ? OR (t0.\"username\" NOT LIKE ? ESCAPE '\\' OR instr(t0.\"username\", ?) != 1))",
      #[Col.text "t1", Col.text "ha%", Col.text "ha"])) "negation flips and/or"
  -- index DDL and JSON carry the collation; it is fingerprint material
  check ((Entity.spec Profile).indexDdl.toList.any fun d =>
      d.contains "COLLATE NOCASE" && d.contains "ix_profile_tenant_username")
    s!"index DDL renders COLLATE NOCASE, got {(Entity.spec Profile).indexDdl}"
  let some ix0 := ((Entity.spec Profile).indexes.toList.head?) |
    throw <| IO.userError "FAIL: the Profile spec lost its index"
  let jx := ix0.toJson
  check ((jx.getObjValAs? String "collate").toOption == some "NOCASE")
    s!"index JSON carries the collation, got {jx.compress}"
  match IndexSpec.fromJson? jx with
  | .ok ix => check (ix.collate == some .nocase) "index JSON round-trips the collation"
  | .error e => throw <| IO.userError s!"FAIL: index JSON parse: {e}"
  let bare : IndexSpec := { columns := #["a"] }
  check ((bare.toJson.getObjVal? "collate").isOk == false) "collate is omitted when unset"
  check (fingerprint [Entity.spec Profile] !=
      fingerprint [{ Entity.spec Profile with
        indexes := #[{ columns := #["tenant", "username"], collate := some .binary }] }])
    "the collation is fingerprint material"
  -- end to end: wildcards, the escape character, ASCII case pairs and
  -- astral-plane scalars, through the full selectP path and through
  -- `countP`, whose `COUNT(*)` is the SQL alone
  if ← strPredDbPath.pathExists then IO.FS.removeFile strPredDbPath
  let leaves : Array ((String → Pred [Profile]) × (String → String → Bool)) :=
    #[(fun p => Pred.prefix (.here Profile.Field.username) p, fun v q => v.startsWith q),
      (fun p => Pred.contains (.here Profile.Field.username) p, fun v q => v.contains q),
      (fun p => Pred.icontains (.here Profile.Field.username) p,
        fun v q => v.toLower.contains q.toLower)]
  let r ← withDb strPredDbPath [Entity.spec Profile] do
    for v in ["ha1", "Hagrid", "habitat", "shard", "ha_1", "ha%x", "ha\\y",
              "𝕏ha", "ha𝕏", "HA"] do
      discard <| insert Profile ⟨"t1", v⟩
    discard <| insert Profile ⟨"t2", "ha2"⟩
    for pat in ["ha", "ha_", "%x", "\\", "𝕏", "a b", "BÜ", "HA", ""] do
      for (mk, ok) in leaves do
        let got ← selectP [Profile] (mk pat)
        let lean ← selectUnplanned [Profile] (fun (u : Stored Profile) => ok u.val.username pat)
        unless got.map (·.val.username) == lean.map (·.val.username) do
          throw (.sqlite s!"FAIL: leaf vs unplanned on {repr pat}: got {got.map (·.val.username)}, \
unplanned says {lean.map (·.val.username)}")
        -- `selectP` re-checks in Lean; `COUNT(*)` does not
        let n ← countP (ts := [Profile]) (mk pat)
        unless n == lean.size do
          throw (.sqlite s!"FAIL: COUNT(*) on {repr pat}: {n} ≠ {lean.size}")
    -- the prefix select is fully pushed and LIMIT-eligible (LDB-04): a
    -- window with a limit is accepted because nothing is residual
    let got ← selectP [Profile] p (window := { limit := some 20 })
    let lean ← selectUnplanned [Profile] (fun (u : Stored Profile) =>
      u.val.tenant == "t1" && u.val.username.startsWith "ha")
    unless got.map (·.val.username) == lean.map (·.val.username) do
      throw (.sqlite s!"FAIL: prefix + window: {got.map (·.val.username)} vs {lean.map (·.val.username)}")
    -- and the cap reached SQL: seed 300 matches, ask for 20
    for i in [0:300] do
      discard <| insert Profile ⟨"t3", s!"ha{i}"⟩
    let bounded ← selectP [Profile]
      (.and (.eq (.here Profile.Field.tenant) .eq "t3")
        (.prefix (.here Profile.Field.username) "ha"))
      (window := { limit := some 20 })
    unless bounded.size == 20 do
      throw (.sqlite s!"FAIL: LIMIT did not bound the prefix fetch: {bounded.size}")
    -- the window is pushed, so the SQL must be exact: `LIKE` alone would
    -- let `Hagrid` take the second slot, and the re-check would then drop
    -- it and return a short page (`ha1` only)
    let page ← selectP [Profile] p (window := { limit := some 2 })
    unless page.map (·.val.username) == #["ha1", "habitat"] do
      throw (.sqlite s!"FAIL: prefix + LIMIT 2: {page.map (·.val.username)}")
    let page ← selectP [Profile] p (window := { offset := 1, limit := some 2 })
    unless page.map (·.val.username) == #["habitat", "ha_1"] do
      throw (.sqlite s!"FAIL: prefix + OFFSET 1 LIMIT 2: {page.map (·.val.username)}")
    -- countP / existsP decide in SQL (`COUNT(*)` / `EXISTS`)
    let n ← countP (ts := [Profile]) p
    unless n == 6 do
      throw (.sqlite s!"FAIL: countP with a prefix leaf: {n} ≠ 6")
    let hag : Pred [Profile] := .prefix (.here Profile.Field.username) "hag"
    let n ← countP (ts := [Profile]) hag
    unless n == 0 do
      throw (.sqlite s!"FAIL: countP counted a case-folded prefix match: {n}")
    if ← existsP (ts := [Profile]) hag then
      throw (.sqlite "FAIL: existsP found a case-folded prefix match")
    -- the plan log shows the pushed prefix with no residual conjunct
    let entries ← readLog 20
    let details := entries.map fun e => (e.getObjValAs? String "detail").toOption.getD ""
    let want := "profile | pushed: (t0.\"tenant\" IS ? AND (t0.\"username\" LIKE ? ESCAPE '\\' "
      ++ "AND instr(t0.\"username\", ?) = 1)), residual conjuncts: 0"
    unless details.any fun d => d == want do
      throw (.sqlite s!"FAIL: log lacks the fully-pushed prefix plan: {details}")
  discard <| expectOk' r "string predicate e2e"
  -- EXPLAIN QUERY PLAN: the (tenant, username) NOCASE index serves the
  -- prefix push. Stats are needed on a table this small for the planner to
  -- prefer the index over a scan — a fact about SQLite, not about the push.
  let db ← SQLite.open strPredDbPath
  db.exec "ANALYZE"
  let (whereSql, binds) := p.approx.renderT
  let stmt ← db.prepare
    s!"EXPLAIN QUERY PLAN SELECT id FROM \"profile\" AS t0 WHERE {inlineBinds whereSql binds}"
  let mut rows : Array String := #[]
  repeat
    if ← stmt.step then rows := rows.push (← stmt.columnText 3) else break
  check (rows.any fun r => r.contains "ix_profile_tenant_username")
    s!"the (tenant, username) NOCASE index serves the prefix push, got {rows}"
  -- the property test: random strings over `%`, `_`, `\`, ASCII case pairs,
  -- a non-ASCII case pair (which neither `lower` nor `toLower` folds) and
  -- an astral-plane scalar agree with the Lean predicate, per leaf —
  -- through `selectP`, through `countP`'s `COUNT(*)`, and as raw SQL in
  -- both polarities (`render … true` is the exact complement)
  if ← strPredDbPath.pathExists then IO.FS.removeFile strPredDbPath
  let mut seed : Nat := 113
  let chars : Array Char := #['a', 'b', 'A', 'B', '\\', '%', '_', 'ü', 'Ü', '𝕏']
  let mut vals : Array String := #[]
  for _ in [0:120] do
    let mut v := ""
    for _ in [0:6] do
      seed := lcg seed
      v := v.push chars[seed % chars.size]!
    vals := vals.push v
  let mut pats : Array String := #["", "a", "𝕏", "Ü", "Ab"]
  for _ in [0:16] do
    let mut v := ""
    for _ in [0:3] do
      seed := lcg seed
      v := v.push chars[seed % chars.size]!
    pats := pats.push v
  let r ← withDb strPredDbPath [Entity.spec Profile] do
    for v in vals do discard <| insert Profile ⟨"t", v⟩
    for pat in pats do
      for (mk, ok) in leaves do
        let got ← selectP [Profile] (mk pat)
        let lean ← selectUnplanned [Profile] (fun (u : Stored Profile) => ok u.val.username pat)
        unless got.map (·.val.username) == lean.map (·.val.username) do
          throw (.sqlite s!"FAIL: property mismatch for {repr pat}: got {got.map (·.val.username)}, \
unplanned says {lean.map (·.val.username)}")
        let n ← countP (ts := [Profile]) (mk pat)
        unless n == lean.size do
          throw (.sqlite s!"FAIL: property COUNT(*) for {repr pat}: {n} ≠ {lean.size}")
  discard <| expectOk' r "string predicate property"
  let db ← SQLite.open strPredDbPath
  for pat in pats do
    for (mk, ok) in leaves do
      for neg in [false, true] do
        let (whereSql, binds) := (mk pat).render Pred.tAlias 0 neg
        let got ← rawUsernames db whereSql binds
        let want := vals.toList.filter fun v => ok v pat != neg
        check (got == want)
          s!"raw SQL {whereSql} (negated: {neg}) for {repr pat}: got {got}, Lean says {want}"

/-! ### Coherence of the tactic's plans

`(reify where').denote .empty r = where' r`: the plan `leandb_plan` emitted is
the lambda, row for row — pushed leaves through their encodings, opaque
leaves through the conjunct they carry. Together with `approx_sound` this
is the whole safety argument: what ships to SQL accepts everything the
lambda accepts. -/

def checkCoherent {ts : List Type} {w : Rows ts → Bool} (p : PlanFor w)
    (rows : Array (Rows ts)) (label : String) : IO Unit := do
  for r in rows do
    check (p.plan.denote .empty r == w r) s!"coherence: {label}"

private def authors : Array (Stored Author) :=
  #[ada, alan, ⟨⟨3⟩, ⟨"x", 40⟩⟩, ⟨⟨4⟩, ⟨"Grace", 29⟩⟩, ⟨⟨5⟩, ⟨"x", 51⟩⟩, ⟨⟨6⟩, ⟨"Ed", 30⟩⟩]
private def books : Array (Stored Book) := #[computable, notes, unrated]
private def bookAuthors : Array (Stored Book × Stored Author) :=
  books.flatMap fun b => authors.map fun a => (b, a)
private def todos : Array (Stored Todo) :=
  #[⟨⟨1⟩, ⟨"write plan", .done⟩⟩, ⟨⟨2⟩, ⟨"build engine", .inProgress⟩⟩, ⟨⟨3⟩, ⟨"ship", .backlog⟩⟩]
private def flags : Array (Stored Flag) := #[⟨⟨1⟩, ⟨true⟩⟩, ⟨⟨2⟩, ⟨false⟩⟩]
private def ranks : Array (Stored MaybeRank) :=
  #[⟨⟨1⟩, ⟨none⟩⟩, ⟨⟨2⟩, ⟨some 3⟩⟩, ⟨⟨3⟩, ⟨some 4⟩⟩, ⟨⟨4⟩, ⟨some 9⟩⟩]
private def priced : Array (Stored Priced) :=
  #[cheap, dear, ⟨⟨3⟩, ⟨⟨500⟩, ⟨5, 7⟩⟩⟩, ⟨⟨4⟩, ⟨⟨700⟩, ⟨0, 5⟩⟩⟩, ⟨⟨5⟩, ⟨⟨10⟩, ⟨9, 5⟩⟩⟩]
def ingredients : Array (Stored Ingredient) :=
  #[⟨⟨1⟩, ⟨"pork", .meat⟩⟩, ⟨⟨2⟩, ⟨"salmon", .fish⟩⟩, ⟨⟨3⟩, ⟨"tofu", .plant⟩⟩]

/-! ### Child-table quantifiers (LEP-0004)

`exists`/`forall` over a related table: the relation is typed by both keys
being `Id α`, so a quantifier over the wrong foreign key is
unrepresentable; `denote` quantifies over a `Snapshot`; `neg` swaps them
exactly; `approx` recurses into the body and the executor's re-check
restores what it widened; the rendering is a correlated subquery. -/

-- parent reference and child key agree on the entity: representable
#check (Pred.forall (ts := [Author]) .id (.here Book.Field.author) .tt : Pred [Author])
-- fk not an `Id`
#check_failure (Pred.forall (ts := [Author]) .id (.here Book.Field.title) .tt : Pred [Author])
-- `Id` of the wrong entity: `Book.author : Id Author` is no key onto `Book`
#check_failure (Pred.forall (ts := [Book]) .id (.here Book.Field.author) .tt : Pred [Book])

/-- Authors all of whose books are rated. -/
def allRatedP : Pred [Author] :=
  Pred.all (.here Book.Field.author) (.isNotNull (.here Book.Field.rating))
/-- Authors with an unrated book. -/
def unratedP : Pred [Author] :=
  Pred.any (.here Book.Field.author) (.isNull (.here Book.Field.rating))
/-- Authors all of whose books have an even-length title: the body is an
    opaque leaf, so `approx` widens the quantifier to vacuous truth. -/
def evenTitlesP : Pred [Author] :=
  Pred.all (.here Book.Field.author) (.opaque fun (b, _) => b.val.title.length % 2 == 0)
/-- Authors with a book titled after themselves — the body reaches the
    outer row. -/
private def selfTitledP : Pred [Author] :=
  Pred.any (.here Book.Field.author)
    (.eq2 (.here Book.Field.title) .eq (.there (.here Author.Field.name)))
/-- Nested: some book of the author whose (1:1) author row is 40 or older —
    a join expressed as a quantifier, at depth 1. -/
private def nestedP : Pred [Author] :=
  Pred.any (.here Book.Field.author)
    (Pred.exists (.here Book.Field.author) .id (.ord (.here Author.Field.age) .ge 40))
/-- Over two tables: the author (table 1) has a book with this book's
    (table 0) title — the quantifier relates both outer tables. -/
private def crossP : Pred [Book, Author] :=
  Pred.exists (.there .id) (.here Book.Field.author)
    (.eq2 (.here Book.Field.title) .eq (.there (.here Book.Field.title)))

private def bookSnap : Pred.Snapshot := Pred.Snapshot.empty.add Book books

/-- The two-fetch answer, by hand. -/
private def allRatedByHand : Array (Stored Author) :=
  authors.filter fun a => books.all fun b => b.val.author != a.ref || b.val.rating.isSome
private def unratedByHand : Array (Stored Author) :=
  authors.filter fun a => books.any fun b => b.val.author == a.ref && b.val.rating.isNone

private def ids (rows : Array (Stored Author)) : Array Int64 := rows.map (·.id.toInt64)

def testQuantifiers : IO Unit := do
  -- denote over a fixture snapshot is the hand-written two-fetch answer
  check (ids (authors.filter (allRatedP.denote bookSnap)) == ids allRatedByHand
      && ids allRatedByHand == #[3, 4, 5, 6])
    s!"forall denotes the two-fetch answer, got {ids (authors.filter (allRatedP.denote bookSnap))}"
  check (ids (authors.filter (unratedP.denote bookSnap)) == ids unratedByHand
      && ids unratedByHand == #[1, 2])
    s!"exists denotes the two-fetch answer, got {ids (authors.filter (unratedP.denote bookSnap))}"
  -- under an empty snapshot forall is vacuous and exists is empty
  check (authors.all (allRatedP.denote .empty) && !(authors.any (unratedP.denote .empty)))
    "empty snapshot: forall vacuous, exists false"
  -- neg is exact and swaps the quantifiers
  for a in authors do
    check (allRatedP.neg.denote bookSnap a == !(allRatedP.denote bookSnap a))
      s!"neg of forall on {a.val.name}"
    check (allRatedP.neg.denote bookSnap a == unratedP.denote bookSnap a)
      s!"neg of forall is the exists on {a.val.name}"
  check ((Pred.Snapshot.empty.rows Book).isEmpty && (bookSnap.rows Author).isEmpty
      && (bookSnap.rows Book).size == 3)
    "snapshot rows by table"
  check ((bookSnap.rows Book).map (·.id.toInt64) == books.map (·.id.toInt64)
      && (bookSnap.rows Book).map (·.val.title) == books.map (·.val.title))
    "every added row comes back through the codec round trip"
  -- approx recurses into the body: the opaque leaf is counted and dropped,
  -- and what remains never excludes a row the plan accepts
  check (evenTitlesP.residuals == 1 && evenTitlesP.approx.residuals == 0) "residual inside a body"
  check (ids (authors.filter (evenTitlesP.denote bookSnap)) == #[1, 3, 4, 5, 6])
    "opaque body denotes its function"
  check (authors.all (evenTitlesP.approx.denote bookSnap)) "approx of an opaque body is vacuous"
  for a in authors do
    check (!(evenTitlesP.denote bookSnap a) || evenTitlesP.approx.denote bookSnap a)
      s!"approx_sound through a quantifier, observed on {a.val.name}"
  -- the plan surface
  check (allRatedP.tables == [0] && !allRatedP.hasJoin) "a quantifier on table 0 is not a join"
  check (crossP.tables == [1, 0] && crossP.hasJoin) "a quantifier reaching two outer tables is a join"
  check ((Pred.and allRatedP unratedP).children.map (fun c => @Entity.tableName c.1 c.2) == ["book"])
    "children deduplicate by table"
  check (nestedP.children.map (fun c => @Entity.tableName c.1 c.2) == ["book", "author"])
    "children collect nested quantifiers"
  -- render, pinned
  check (unratedP.renderT ==
      ("EXISTS (SELECT 1 FROM \"book\" AS s0 WHERE s0.\"author\" IS t0.\"id\" AND s0.\"rating\" IS NULL)", #[]))
    s!"exists render, got {repr unratedP.renderT}"
  check (allRatedP.renderT ==
      ("NOT EXISTS (SELECT 1 FROM \"book\" AS s0 WHERE s0.\"author\" IS t0.\"id\" AND s0.\"rating\" IS NULL)", #[]))
    s!"forall render negates the body, got {repr allRatedP.renderT}"
  check (selfTitledP.renderT ==
      ("EXISTS (SELECT 1 FROM \"book\" AS s0 WHERE s0.\"author\" IS t0.\"id\" AND s0.\"title\" IS t0.\"name\")", #[]))
    s!"body reaches the outer alias, got {repr selfTitledP.renderT}"
  check (nestedP.renderT ==
      ("EXISTS (SELECT 1 FROM \"book\" AS s0 WHERE s0.\"author\" IS t0.\"id\" AND EXISTS (SELECT 1 FROM \"author\" AS s1 WHERE s1.\"id\" IS s0.\"author\" AND s1.\"age\" >= ?))",
        #[.int 40]))
    s!"nested render, got {repr nestedP.renderT}"
  check (crossP.renderT ==
      ("EXISTS (SELECT 1 FROM \"book\" AS s0 WHERE s0.\"author\" IS t1.\"id\" AND s0.\"title\" IS t0.\"title\")", #[]))
    s!"two-table render, got {repr crossP.renderT}"
  check (evenTitlesP.approx.renderT ==
      ("NOT EXISTS (SELECT 1 FROM \"book\" AS s0 WHERE s0.\"author\" IS t0.\"id\" AND 0)", #[]))
    s!"approx of an opaque body renders vacuous, got {repr evenTitlesP.approx.renderT}"
  check (allRatedP.render (fun _ => "t0") == allRatedP.renderT)
    "single-table aliasing agrees on table 0"
  -- `pred%`: the tactic's reflection as a term
  let agePP : Pred [Author] := pred% [Author] fun a => a.val.age ≥ 40
  check (agePP.renderT == agePlan.plan.renderT && agePP.residuals == 0)
    "pred% reflects like leandb_plan"
  let n := 41
  let capPP : Pred [Author] := pred% [Author] fun a => a.val.age ≥ n
  check (capPP.renderT == (capturedPlan 41).plan.renderT) "pred% binds captured variables"
  let joinPP : Pred [Book, Author] := pred% [Book, Author] fun (b, a) =>
    b.val.author == a.ref && a.val.age ≥ 40 && b.val.rating == none
  check (joinPP.renderT == joinPlan.plan.renderT) "pred% over a tuple lambda"
  for r in bookAuthors do
    check (joinPP.denote .empty r == joinPlan.plan.denote .empty r) "pred% plan is coherent"
  let allRatedPP : Pred [Author] :=
    Pred.all (.here Book.Field.author) (pred% [Book, Author] fun (b, _) => b.val.rating.isSome)
  check (allRatedPP.renderT == allRatedP.renderT) "pred% as a quantifier body"
  let residualPP : Pred [Author] := pred% [Author] opaquePred
  check (residualPP.residuals == 1) "pred% falls back to an opaque leaf"

def testCoherence : IO Unit := do
  checkCoherent agePlan authors "agePlan"
  checkCoherent (capturedPlan 41) authors "capturedPlan 41"
  checkCoherent joinPlan bookAuthors "joinPlan"
  checkCoherent somePlan books "somePlan"
  checkCoherent enumPlan todos "enumPlan"
  checkCoherent boolPlan flags "boolPlan"
  checkCoherent residualPlan authors "residualPlan (the opaque leaf is the conjunct)"
  checkCoherent dbFnPlan authors "dbFnPlan"
  checkCoherent isNonePlan books "isNonePlan"
  checkCoherent isSomePlan books "isSomePlan"
  checkCoherent orPlan authors "orPlan"
  checkCoherent notPlan authors "notPlan"
  checkCoherent itePlan authors "itePlan"
  checkCoherent iteResidualPlan authors "iteResidualPlan"
  checkCoherent nullableOrderPlan ranks "nullableOrderPlan"
  checkCoherent enumOrderPlan todos "enumOrderPlan"
  checkCoherent orResidualPlan authors "orResidualPlan (the opaque leaf is the whole disjunction)"
  checkCoherent matchPlan todos "matchPlan"
  checkCoherent weightPlan todos "weightPlan"
  checkCoherent (weightCapturedPlan 1) todos "weightCapturedPlan 1"
  checkCoherent (weightCapturedPlan 0) todos "weightCapturedPlan 0"
  checkCoherent (weightCapturedPlan 3) todos "weightCapturedPlan 3"
  checkCoherent newtypeEqPlan priced "newtypeEqPlan"
  checkCoherent newtypeLePlan priced "newtypeLePlan"
  checkCoherent (newtypeCapturedPlan 700) priced "newtypeCapturedPlan 700"
  checkCoherent (newtypeGePlan 700) priced "newtypeGePlan 700"
  checkCoherent (newtypeAndPlan 700) priced "newtypeAndPlan 700"
  checkCoherent foreignProjPlan priced "foreignProjPlan"
  checkCoherent foreignProjEqPlan priced "foreignProjEqPlan"
  for d in ClosedEnum.all (α := Diet) do
    checkCoherent (allowsPlan d) ingredients s!"allowsPlan {repr d}"
    checkCoherent (paramFirstPlan d) ingredients s!"paramFirstPlan {repr d}"
    checkCoherent (columnFirstPlan d) ingredients s!"columnFirstPlan {repr d}"
    checkCoherent (opaqueParamPlan d) ingredients s!"opaqueParamPlan {repr d}"
  checkCoherent (natParamPlan 5) ingredients "natParamPlan 5"
  checkCoherent (natParamPlan 2) ingredients "natParamPlan 2"
