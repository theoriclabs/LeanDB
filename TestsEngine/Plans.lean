import TestsEngine.ClosedWorlds

/-! Plan reflection (M4): pushdown as fetch narrowing, and the plan fixtures
(`Priced`, `Ingredient`, …) later modules reuse. -/

open LeanDb

/-! ## Plan reflection (M4: pushdown as fetch narrowing) -/

def agePlan : PlanFor (ts := [Author]) (fun (a : Stored Author) => a.val.age ≥ 40) := by leandb_plan

def capturedPlan (n : Nat) : PlanFor (ts := [Author]) (fun (a : Stored Author) => a.val.age ≥ n) := by
  leandb_plan

def joinPlan : PlanFor (ts := [Book, Author]) (fun (r : Stored Book × Stored Author) =>
    r.1.val.author == r.2.ref && r.2.val.age ≥ 40 && r.1.val.rating == none) := by leandb_plan

def somePlan : PlanFor (ts := [Book]) (fun (b : Stored Book) => b.val.rating == some 4.5) := by
  leandb_plan

def enumPlan : PlanFor (ts := [Todo]) (fun (t : Stored Todo) => t.val.status == Status.done) := by
  leandb_plan

structure Flag where
  on : Bool
  deriving LeanDb.Entity
def boolPlan : PlanFor (ts := [Flag]) (fun (f : Stored Flag) => f.val.on) := by leandb_plan

def opaquePred (a : Stored Author) : Bool := a.val.age % 2 == 0
def residualPlan : PlanFor (ts := [Author]) opaquePred := by leandb_plan

@[db] private def Author.isAdult (a : Author) : Bool := a.age ≥ 40
def dbFnPlan : PlanFor (ts := [Author]) (fun (a : Stored Author) => a.val.isAdult) := by leandb_plan

def isNonePlan : PlanFor (ts := [Book]) (fun (b : Stored Book) => b.val.rating.isNone) := by leandb_plan
def isSomePlan : PlanFor (ts := [Book]) (fun (b : Stored Book) => b.val.rating.isSome) := by leandb_plan

def orPlan : PlanFor (ts := [Author]) (fun (a : Stored Author) =>
    a.val.age < 30 || a.val.age > 50) := by leandb_plan

def notPlan : PlanFor (ts := [Author]) (fun (a : Stored Author) => !(a.val.age ≥ 40)) := by leandb_plan

-- `if` on a column comparison: the shape a midnight-wrapping opening-hours
-- predicate takes (`if closes < opens then … else …`)
def itePlan : PlanFor (ts := [Author]) (fun (a : Stored Author) =>
    if a.val.age < 30 then a.val.name == "x" else a.val.age > 50) := by leandb_plan
def iteResidualPlan : PlanFor (ts := [Author]) (fun (a : Stored Author) =>
    if opaquePred a then a.val.age < 30 else true) := by leandb_plan

def nullableOrderPlan : PlanFor (ts := [MaybeRank]) (fun (r : Stored MaybeRank) =>
    decide (r.val.score < some 4)) := by
  leandb_plan

def enumOrderPlan : PlanFor (ts := [Todo]) (fun (t : Stored Todo) =>
    decide (t.val.status < Status.done)) := by
  leandb_plan

def orResidualPlan : PlanFor (ts := [Author]) (fun (a : Stored Author) =>
    a.val.age < 30 || opaquePred a) := by leandb_plan

def matchPlan : PlanFor (ts := [Todo]) (fun (t : Stored Todo) =>
    match t.val.status with | .done => false | _ => true) := by leandb_plan

@[db] private def Status.weight : Status → Nat
  | .backlog => 0 | .inProgress => 1 | .done => 2
def weightPlan : PlanFor (ts := [Todo]) (fun (t : Stored Todo) => t.val.status.weight ≥ 1) := by
  leandb_plan

def weightCapturedPlan (n : Nat) : PlanFor (ts := [Todo]) (fun (t : Stored Todo) =>
    t.val.status.weight ≥ n) := by leandb_plan

/-! Validated newtypes: a column stored *through* a projection. The
    planner may only unwrap the projection when it is the codec's own
    encoding — `Milli` qualifies, `Span` (whose codec mixes both fields)
    does not, and must stay residual. -/

structure Milli where
  v : Nat
  deriving Repr, DecidableEq

private instance : ColCodec Milli := ColCodec.via (·.v) (.ok ⟨·⟩)

structure Span where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

private instance : ColCodec Span :=
  ColCodec.via (fun s => s.lo * 1000 + s.hi) (fun n => .ok ⟨n / 1000, n % 1000⟩)

structure Priced where
  price : Milli
  span : Span
  deriving LeanDb.Entity

def newtypeEqPlan : PlanFor (ts := [Priced]) (fun (r : Stored Priced) => r.val.price.v == 500) := by
  leandb_plan

def newtypeLePlan : PlanFor (ts := [Priced]) (fun (r : Stored Priced) =>
    r.val.price.v ≤ 500) := by leandb_plan

def newtypeCapturedPlan (n : Nat) : PlanFor (ts := [Priced]) (fun (r : Stored Priced) =>
    r.val.price.v ≤ n) := by leandb_plan

def newtypeGePlan (n : Nat) : PlanFor (ts := [Priced]) (fun (r : Stored Priced) =>
    r.val.price.v ≥ n) := by leandb_plan

def newtypeAndPlan (n : Nat) : PlanFor (ts := [Priced]) (fun (r : Stored Priced) =>
    r.val.price.v ≤ n && r.val.price.v ≥ 10) := by leandb_plan

/-- The guard doing its job: same syntactic shape, different codec. -/
def foreignProjPlan : PlanFor (ts := [Priced]) (fun (r : Stored Priced) =>
    r.val.span.lo ≤ 5) := by leandb_plan

def foreignProjEqPlan : PlanFor (ts := [Priced]) (fun (r : Stored Priced) =>
    r.val.span.hi == 5) := by leandb_plan

/-! Case splits on a *captured parameter* of closed-enum type: after the
    column split, a `@[db]` function that inspects its parameter before
    its column argument (or a derived form like `!(d.forbids.contains k)`)
    is stuck on the parameter; the tactic splits on its world too, with a
    value/value guard. -/

inductive Diet where
  | vegetarian | pescatarian | omnivore
  deriving Repr, DecidableEq, LeanDb.ClosedEnum

inductive Kind where
  | meat | fish | plant
  deriving Repr, DecidableEq, LeanDb.ClosedEnum

structure Ingredient where
  name : String
  kind : Kind
  deriving Repr, LeanDb.Entity

private def Diet.forbids : Diet → List Kind
  | .vegetarian => [.meat, .fish] | .pescatarian => [.meat] | .omnivore => []

/-- The derived form: list membership, no `match` on the column at all. -/
@[db] def Diet.allows (d : Diet) (k : Kind) : Bool := !(d.forbids.contains k)

/-- Matches on the parameter first: `whnf` is stuck on `d` once the
    column has been substituted. -/
@[db] def Diet.allowsParamFirst (d : Diet) (k : Kind) : Bool :=
  match d with
  | .omnivore => true
  | .pescatarian => k != .meat
  | .vegetarian => k == .plant

/-- Matches on the column first: the column split alone leaves
    `d OP constant`, the plain value/value path. -/
@[db] private def Diet.allowsColumnFirst (d : Diet) (k : Kind) : Bool :=
  match k with
  | .plant => true
  | .fish => d != .vegetarian
  | .meat => d == .omnivore

def allowsPlan (d : Diet) : PlanFor (ts := [Ingredient]) (fun (i : Stored Ingredient) =>
    d.allows i.val.kind) := by leandb_plan

def paramFirstPlan (d : Diet) : PlanFor (ts := [Ingredient]) (fun (i : Stored Ingredient) =>
    d.allowsParamFirst i.val.kind) := by leandb_plan

def columnFirstPlan (d : Diet) : PlanFor (ts := [Ingredient]) (fun (i : Stored Ingredient) =>
    d.allowsColumnFirst i.val.kind) := by leandb_plan

/-- A captured `Nat` is not a closed world: after the column split the
    branch `kindBonus n .plant` is stuck on `n` and must stay residual. -/
private def kindBonus (n : Nat) (k : Kind) : Bool :=
  match k with | .plant => n > 3 | _ => false
def natParamPlan (n : Nat) : PlanFor (ts := [Ingredient]) (fun (i : Stored Ingredient) =>
    kindBonus n i.val.kind) := by leandb_plan

/-- An enum parameter inside a genuinely opaque function: the split fires
    but no branch can be evaluated, so the conjunct stays residual. -/
@[irreducible] private def dietOpaque (d : Diet) (k : Kind) : Bool :=
  d == .omnivore || k == .plant
def opaqueParamPlan (d : Diet) : PlanFor (ts := [Ingredient]) (fun (i : Stored Ingredient) =>
    dietOpaque d i.val.kind) := by leandb_plan

/-- A plan golden: the SQL of its pushable projection, the bind values in
    placeholder order, and the residual count. -/
def checkPlan (p : PlanFor w) (sql : String) (binds : Array Col) (residual : Nat)
    (label : String) : IO Unit :=
  let got := (p.plan.approx.renderT, p.plan.residuals)
  unless got == ((sql, binds), residual) do
    throw <| IO.userError s!"FAIL: {label}: got {repr got}"

def testPlans : IO Unit := do
  checkPlan agePlan "t0.\"age\" >= ?" #[.int 40] 0 "age plan fully pushed"
  checkPlan (capturedPlan 41) "t0.\"age\" >= ?" #[.int 41] 0 "captured variable as bound param"
  checkPlan joinPlan
    "((t0.\"author\" IS t1.\"id\" AND t1.\"age\" >= ?) AND t0.\"rating\" IS ?)" #[.int 40, .null] 0
    "equi-join pushes as eq2 + per-table conds"
  check joinPlan.plan.approx.hasJoin "join plan routes to joined executor"
  checkPlan somePlan "t0.\"rating\" IS ?" #[.real 4.5] 0 "some-literal via Option codec"
  checkPlan enumPlan "t0.\"status\" IS ?" #[.text "done"] 0 "closed enum pushes as its name"
  checkPlan boolPlan "t0.\"on\" IS ?" #[.int 1] 0 "bare Bool column"
  checkPlan residualPlan "1" #[] 1 "opaque predicate is fully residual"
  checkPlan dbFnPlan "t0.\"age\" >= ?" #[.int 40] 0 "@[db] def unfolds"
  checkPlan isNonePlan "t0.\"rating\" IS NULL" #[] 0 "isNone as IS NULL"
  checkPlan isSomePlan "t0.\"rating\" IS NOT NULL" #[] 0 "isSome as IS NOT NULL"
  checkPlan orPlan "(t0.\"age\" < ? OR t0.\"age\" > ?)" #[.int 30, .int 50] 0
    "disjunction pushes whole"
  checkPlan notPlan "t0.\"age\" < ?" #[.int 40] 0 "negation is exact"
  checkPlan itePlan
    "((t0.\"age\" < ? AND t0.\"name\" IS ?) OR (t0.\"age\" >= ? AND t0.\"age\" > ?))"
    #[.int 30, .text "x", .int 30, .int 50] 0
    "if-then-else on columns pushes as (c ∧ t) ∨ (¬c ∧ e)"
  checkPlan iteResidualPlan "1" #[] 1 "if with an opaque condition is fully residual"
  checkPlan nullableOrderPlan "1" #[] 1 "nullable ordering remains residual"
  checkPlan enumOrderPlan "(t0.\"status\" IS ? OR t0.\"status\" IS ?)"
    #[.text "backlog", .text "inProgress"] 0
    "closed-enum ordering case-splits instead of using SQL text order"
  checkPlan orResidualPlan "1" #[] 1 "or with unpushable side is fully residual"
  checkPlan matchPlan "(t0.\"status\" IS ? OR t0.\"status\" IS ?)"
    #[.text "backlog", .text "inProgress"] 0
    "match on closed enum case-splits to a disjunction"
  checkPlan weightPlan "(t0.\"status\" IS ? OR t0.\"status\" IS ?)"
    #[.text "inProgress", .text "done"] 0
    "enum-table function case-splits, false branches drop"
  -- the value/value guards a case split leaves behind compare two values
  -- that are both known when the plan is built (`Pred.vvOrd`), so `0 ≥ 1`
  -- folds to `ff` and drops its branch: only the surviving columns reach SQL
  checkPlan (weightCapturedPlan 1) "(t0.\"status\" IS ? OR t0.\"status\" IS ?)"
    #[.text "inProgress", .text "done"] 0
    "case split against a captured threshold folds the value tests"
  checkPlan newtypeEqPlan "t0.\"price\" IS ?" #[.int 500] 0
    "newtype projection that is the codec's encoding pushes (eq, literal)"
  checkPlan newtypeLePlan "t0.\"price\" <= ?" #[.int 500] 0
    "ordering through the encoding projection pushes (literal)"
  checkPlan (newtypeCapturedPlan 700) "t0.\"price\" <= ?" #[.int 700] 0
    "ordering through the encoding projection pushes (captured variable)"
  checkPlan (newtypeGePlan 700) "t0.\"price\" >= ?" #[.int 700] 0
    "reverse ordering through the encoding projection pushes"
  checkPlan (newtypeAndPlan 700) "(t0.\"price\" <= ? AND t0.\"price\" >= ?)" #[.int 700, .int 10] 0
    "both bounds through the projection push"
  checkPlan foreignProjPlan "1" #[] 1
    "projection that is not the codec's encoding stays residual (order)"
  checkPlan foreignProjEqPlan "1" #[] 1
    "projection that is not the codec's encoding stays residual (equality)"
  -- captured closed-enum parameter: the world of `d` is split too, guarded
  -- by `d IS 'c'` — known at plan build, so every guard but one folds away
  -- and both match orders leave the same column condition
  checkPlan (paramFirstPlan .vegetarian) "t0.\"kind\" IS ?" #[.text "plant"] 0
    "@[db] function matching on the parameter first splits on its world"
  checkPlan (columnFirstPlan .vegetarian) "t0.\"kind\" IS ?" #[.text "plant"] 0
    "@[db] function matching on the column first reaches the same plan"
  for d in ClosedEnum.all (α := Diet) do
    check ((allowsPlan d).plan.residuals == 0)
      s!"derived allows ({repr d}) pushes with residual 0"
    check ((paramFirstPlan d).plan.residuals == 0)
      s!"param-first allows ({repr d}) pushes with residual 0"
    check ((columnFirstPlan d).plan.residuals == 0)
      s!"column-first allows ({repr d}) pushes with residual 0"
  checkPlan (allowsPlan .vegetarian) "(t0.\"kind\" IS NOT ? AND t0.\"kind\" IS NOT ?)"
    #[.text "meat", .text "fish"] 0 "derived allows folds to the forbidden kinds"
  -- omnivore forbids nothing: the whole conjunct folds to `true` — no
  -- narrowing, no residual
  checkPlan (paramFirstPlan .omnivore) "1" #[] 0 "a diet that allows everything folds to tt"
  checkPlan (natParamPlan 5) "1" #[] 1 "captured Nat inside a non-@[db] function stays residual"
  checkPlan (opaqueParamPlan .omnivore) "1" #[] 1
    "enum parameter inside an opaque function stays residual"
