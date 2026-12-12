import Lean
import LeanDb.World

/-! # `LeanDb.Query` — Unified Typed `Query S Out`, `View`, & `where%`/`on%` Reifier (`Principle 4`)

- `SqlExpr` pushdown AST with polarity-preserving `SqlExpr.conservative` over-approximation.
- `where%` and `on%` boundary reifiers: write ordinary Lean lambdas (`fun r => r.val.status == "active" && isPartner r.val`),
  automatically pushing `SqlScalar` predicates to SQL while evaluating arbitrary Lean predicates residually.
- `ScanPlan` / `JoinPlan` with compile-time `.requireIndex` verification (`by decide`).
- Unified monadic `Query S Out` + `abbrev View S In Out := In → Query S Out` interpreted identically
  by `World.runQuery`, SQLite, and Postgres.
-/

namespace LeanDb

open Lean Elab Meta Term

-- ============================================================================
-- SQL Pushdown Expression AST & Sound Conservative Over-Approximation
-- ============================================================================

inductive SqlCmpOp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, BEq, DecidableEq

inductive SqlExpr where
  | tru
  | fls
  | cmp (col : String) (op : SqlCmpOp) (lit : SqlAtom)
  | isNull (col : String)
  | isNotNull (col : String)
  | and (a b : SqlExpr)
  | or (a b : SqlExpr)
  | not (e : SqlExpr)
  | residual
  deriving Repr, BEq

namespace SqlExpr

/-- Evaluate a `SqlExpr` against a projected column map + residual oracle (used for soundness proofs). -/
def eval (env : String → Option SqlAtom) (resOracle : Bool) : SqlExpr → Bool
  | .tru => true
  | .fls => false
  | .residual => resOracle
  | .isNull col => match env col with | none => true | some .null => true | some _ => false
  | .isNotNull col => match env col with | some a => !a.isNull | none => false
  | .cmp col op lit =>
    let lhs := (env col).getD .null
    match op with
    | .eq => lhs == lit
    | .ne => lhs != lit
    | .lt => !lhs.isNull && !lit.isNull && compare lhs lit == .lt
    | .le => !lhs.isNull && !lit.isNull && (compare lhs lit == .lt || compare lhs lit == .eq)
    | .gt => !lhs.isNull && !lit.isNull && compare lhs lit == .gt
    | .ge => !lhs.isNull && !lit.isNull && (compare lhs lit == .gt || compare lhs lit == .eq)
  | .and a b => eval env resOracle a && eval env resOracle b
  | .or a b => eval env resOracle a || eval env resOracle b
  | .not a => !(eval env resOracle a)

def mkAnd : SqlExpr → SqlExpr → SqlExpr
  | .fls, _ | _, .fls => .fls
  | .tru, y => y
  | x, .tru => x
  | x, y => .and x y

def mkOr : SqlExpr → SqlExpr → SqlExpr
  | .tru, _ | _, .tru => .tru
  | .fls, y => y
  | x, .fls => x
  | x, y => .or x y

def mkNot : SqlExpr → SqlExpr
  | .tru => .fls
  | .fls => .tru
  | x => .not x

/-- Polarity-aware over-approximation (`pos = true` over-approximates; `pos = false` under-approximates).
    Drops `.residual` and any unprojected column safely so SQL NEVER filters out a matching row. -/
def conservativeWith (isProj : String → Bool) (pos : Bool) : SqlExpr → SqlExpr
  | .tru => .tru
  | .fls => .fls
  | .residual => if pos then .tru else .fls
  | .cmp col op lit => if isProj col then .cmp col op lit else (if pos then .tru else .fls)
  | .isNull col => if isProj col then .isNull col else (if pos then .tru else .fls)
  | .isNotNull col => if isProj col then .isNotNull col else (if pos then .tru else .fls)
  | .and a b => mkAnd (conservativeWith isProj pos a) (conservativeWith isProj pos b)
  | .or a b => mkOr (conservativeWith isProj pos a) (conservativeWith isProj pos b)
  | .not a => mkNot (conservativeWith isProj (!pos) a)

def conservative (isProj : String → Bool) (e : SqlExpr) : SqlExpr :=
  conservativeWith isProj true e

/-- Collect top-level conjunctive equality and range columns for index-coverage checks. -/
def indexCols : SqlExpr → Array String × Array String
  | .cmp col .eq _ => (#[col], #[])
  | .cmp col .lt _ | .cmp col .le _ | .cmp col .gt _ | .cmp col .ge _ => (#[], #[col])
  | .and a b =>
    let (e1, r1) := indexCols a
    let (e2, r2) := indexCols b
    let dedup (xs ys : Array String) := ys.foldl (fun acc s => if acc.contains s then acc else acc.push s) xs
    (dedup e1 e2, dedup r1 r2)
  | _ => (#[], #[])

/-- Ordered prefix candidates tested against `Table.hasIndexPrefix` (`eqCols` in order, plus optional leading range col). -/
def indexPrefixCols (e : SqlExpr) : Array String :=
  let (eqs, rngs) := indexCols e
  match rngs[0]? with
  | some r => if eqs.contains r then eqs else eqs.push r
  | none => eqs

end SqlExpr

-- ============================================================================
-- Typed Predicates & Join Conditions (`Pred V`, `JoinOn A B`)
-- ============================================================================

structure Pred (V : Type) where
  eval      : Row V → Bool
  sql       : SqlExpr := .residual
  indexCols : Array String := #[]

private def listDedupAppend (xs ys : List String) : List String :=
  xs ++ ys.filter (fun s => !xs.contains s)

namespace Pred
def tru : Pred V := { eval := fun _ => true, sql := .tru, indexCols := #[] }
def residual (f : Row V → Bool) : Pred V := { eval := f, sql := .residual, indexCols := #[] }
def and (a b : Pred V) : Pred V where
  eval r := a.eval r && b.eval r
  sql := .and a.sql b.sql
  indexCols := (listDedupAppend a.indexCols.toList b.indexCols.toList).toArray
end Pred

structure JoinOn (A B : Type) where
  eval      : Row A → Row B → Bool
  leftCol?  : Option String := none
  rightCol? : Option String := none

-- ============================================================================
-- `where%` and `on%` Boundary Reifiers (Reify-Then-Plan)
-- ============================================================================

private partial def extractRowCol? (rowFVar : FVarId) (e : Expr) : MetaM (Option String) := do
  let e := e.consumeMData
  if !e.isApp then
    if let .proj structName idx inner := e then
      let inner := inner.consumeMData
      if inner.isAppOf ``Row.val && inner.getAppArgs.back? == some (.fvar rowFVar) then
        let fields := Lean.getStructureFields (← getEnv) structName
        if let some fn := fields[idx]? then
          return some fn.getString!
    return none
  let fn := e.getAppFn
  let args := e.getAppArgs
  if let .const c _ := fn then
    if c == ``Row.id && args.size ≥ 2 && args.back! == .fvar rowFVar then return some "_id"
    if c == ``Row.rev && args.size ≥ 2 && args.back! == .fvar rowFVar then return some "_rev"
    if c == ``Subtype.val && args.size ≥ 3 then
      return ← extractRowCol? rowFVar args.back!
    if let some lastArg := args.back? then
      let inner := lastArg.consumeMData
      if inner.isAppOf ``Row.val && inner.getAppArgs.back? == some (.fvar rowFVar) then
        match c with
        | .str _ fieldName => return some fieldName
        | _ => return none
  return none

private def mentionsFVar (fv : FVarId) (e : Expr) : Bool :=
  (e.find? fun | .fvar id => id == fv | _ => false).isSome

private def flipCmp : SqlCmpOp → SqlCmpOp
  | .eq => .eq | .ne => .ne | .lt => .gt | .le => .ge | .gt => .lt | .ge => .le

/-- Unbiased SQL comparison for system `_id`/`_rev` `UInt64` columns (`1, 2, ...`, never sign-biased). -/
def sysU64SqlCmp (col : String) (op : SqlCmpOp) (u : UInt64) : SqlExpr :=
  if u.toNat ≤ 9223372036854775807 then .cmp col op (.int64 (Int64.ofNat u.toNat))
  else .residual

private def mkSqlCmpExpr (col : String) (op : SqlCmpOp) (litExpr : Expr) : MetaM (Option Expr) := do
  let litTy ← inferType litExpr
  let opName := match op with
    | .eq => ``SqlCmpOp.eq | .ne => ``SqlCmpOp.ne | .lt => ``SqlCmpOp.lt
    | .le => ``SqlCmpOp.le | .gt => ``SqlCmpOp.gt | .ge => ``SqlCmpOp.ge
  if (col == "_rev" || col == "_id") && (← isDefEq litTy (mkConst ``UInt64)) then
    return some (mkApp3 (mkConst ``sysU64SqlCmp) (mkStrLit col) (mkConst opName) litExpr)
  let scTy ← mkAppM ``SqlScalar #[litTy]
  let some scInst ← synthInstance? scTy | return none
  let atomExpr ← mkAppOptM ``SqlScalar.toSql #[litTy, scInst, litExpr]
  return some (mkApp3 (mkConst ``SqlExpr.cmp) (mkStrLit col) (mkConst opName) atomExpr)

private partial def reifySqlExpr (rowFVar : FVarId) (e : Expr) : MetaM (Expr × Array String × Array String) := do
  let e := e.consumeMData
  let fn := e.getAppFn
  let args := e.getAppArgs
  if let .const c _ := fn then
    if c == ``Bool.and && args.size == 2 then
      let (ea, eq1, r1) ← reifySqlExpr rowFVar args[0]!
      let (eb, eq2, r2) ← reifySqlExpr rowFVar args[1]!
      let dedup (xs ys : Array String) := ys.foldl (fun acc s => if acc.contains s then acc else acc.push s) xs
      return (mkApp2 (mkConst ``SqlExpr.and) ea eb, dedup eq1 eq2, dedup r1 r2)
    if c == ``Bool.or && args.size == 2 then
      let (ea, _, _) ← reifySqlExpr rowFVar args[0]!
      let (eb, _, _) ← reifySqlExpr rowFVar args[1]!
      return (mkApp2 (mkConst ``SqlExpr.or) ea eb, #[], #[])
    if c == ``Bool.not && args.size == 1 then
      let (ea, _, _) ← reifySqlExpr rowFVar args[0]!
      return (mkApp (mkConst ``SqlExpr.not) ea, #[], #[])
    if c == ``Option.isNone && args.size ≥ 2 then
      if let some col ← extractRowCol? rowFVar args.back! then
        return (mkApp (mkConst ``SqlExpr.isNull) (mkStrLit col), #[], #[])
    if c == ``Option.isSome && args.size ≥ 2 then
      if let some col ← extractRowCol? rowFVar args.back! then
        return (mkApp (mkConst ``SqlExpr.isNotNull) (mkStrLit col), #[], #[])
    -- Binary comparisons: `BEq.beq`, `bne`, `decide (a < b)`, `decide (a ≤ b)`, etc.
    let cmpInfo? : Option (SqlCmpOp × Expr × Expr) :=
      if (c == ``BEq.beq || c == ``bne) && args.size ≥ 4 then
        some (if c == ``BEq.beq then .eq else .ne, args[args.size - 2]!, args[args.size - 1]!)
      else if c == ``decide && args.size ≥ 2 then
        let prop := args[0]!.consumeMData
        let pf := prop.getAppFn; let pa := prop.getAppArgs
        match pf with
        | .const ``LT.lt _ => if pa.size ≥ 4 then some (.lt, pa[pa.size - 2]!, pa[pa.size - 1]!) else none
        | .const ``LE.le _ => if pa.size ≥ 4 then some (.le, pa[pa.size - 2]!, pa[pa.size - 1]!) else none
        | .const ``GT.gt _ => if pa.size ≥ 4 then some (.gt, pa[pa.size - 2]!, pa[pa.size - 1]!) else none
        | .const ``GE.ge _ => if pa.size ≥ 4 then some (.ge, pa[pa.size - 2]!, pa[pa.size - 1]!) else none
        | .const ``Eq _    => if pa.size ≥ 3 then some (.eq, pa[pa.size - 2]!, pa[pa.size - 1]!) else none
        | .const ``Ne _    => if pa.size ≥ 3 then some (.ne, pa[pa.size - 2]!, pa[pa.size - 1]!) else none
        | _ => none
      else none
    if let some (op, lhs, rhs) := cmpInfo? then
      if let some col ← extractRowCol? rowFVar lhs then
        if !mentionsFVar rowFVar rhs then
          if let some se ← mkSqlCmpExpr col op rhs then
            let (eqs, rngs) := match op with | .eq => (#[col], #[]) | .ne => (#[], #[]) | _ => (#[], #[col])
            return (se, eqs, rngs)
      if let some col ← extractRowCol? rowFVar rhs then
        if !mentionsFVar rowFVar lhs then
          let op' := flipCmp op
          if let some se ← mkSqlCmpExpr col op' lhs then
            let (eqs, rngs) := match op' with | .eq => (#[col], #[]) | .ne => (#[], #[]) | _ => (#[], #[col])
            return (se, eqs, rngs)
  return (mkConst ``SqlExpr.residual, #[], #[])

private def mkStringArrayExpr (xs : Array String) : MetaM Expr :=
  mkArrayLit (mkConst ``String) (xs.toList.map mkStrLit)

/-- Reify a plain Lean predicate `fun r => ...` into a `Pred V` carrying both the exact Lean closure
    and a conservatively-extracted `SqlExpr` + static `indexCols`. -/
elab "where%" fnStx:term : term <= expectedType => do
  let et ← whnf expectedType
  let valTy ← if et.isAppOfArity ``Pred 1 then pure et.appArg! else mkFreshTypeMVar
  let fnExpected ← mkArrow (mkApp (mkConst ``Row) valTy) (mkConst ``Bool)
  let fnExpr ← elabTermEnsuringType fnStx (some fnExpected)
  Term.synthesizeSyntheticMVarsNoPostponing
  let fnExpr ← instantiateMVars fnExpr
  let (sqlExpr, idxCols) ← lambdaTelescope fnExpr fun xs body => do
    if h : xs.size = 1 then
      let (se, eqs, rngs) ← reifySqlExpr xs[0].fvarId! body
      let cols := match rngs[0]? with | some r => if eqs.contains r then eqs else eqs.push r | none => eqs
      return (se, cols)
    else return (mkConst ``SqlExpr.residual, #[])
  let colsExpr ← mkStringArrayExpr idxCols
  return mkApp4 (mkConst ``Pred.mk) valTy fnExpr sqlExpr colsExpr

/-- Reify a plain Lean join condition `fun a b => a.id == b.val.parentId` into a `JoinOn A B`. -/
elab "on%" fnStx:term : term <= expectedType => do
  let et ← whnf expectedType
  let (aTy, bTy) ← if et.isAppOfArity ``JoinOn 2 then pure (et.appFn!.appArg!, et.appArg!)
                   else pure (← mkFreshTypeMVar, ← mkFreshTypeMVar)
  let fnExpected ← mkArrow (mkApp (mkConst ``Row) aTy) (← mkArrow (mkApp (mkConst ``Row) bTy) (mkConst ``Bool))
  let fnExpr ← elabTermEnsuringType fnStx (some fnExpected)
  Term.synthesizeSyntheticMVarsNoPostponing
  let fnExpr ← instantiateMVars fnExpr
  let (lCol?, rCol?) ← lambdaTelescope fnExpr fun xs body => do
    if h : xs.size = 2 then
      let body := body.consumeMData
      let fn := body.getAppFn; let args := body.getAppArgs
      let eqPair? : Option (Expr × Expr) :=
        match fn with
        | .const ``BEq.beq _ => if args.size ≥ 4 then some (args[args.size - 2]!, args[args.size - 1]!) else none
        | .const ``decide _ =>
          if args.size ≥ 2 then
            let p := args[0]!.consumeMData
            if p.isAppOf ``Eq && p.getAppArgs.size ≥ 3 then some (p.getAppArgs[p.getAppArgs.size - 2]!, p.getAppArgs[p.getAppArgs.size - 1]!) else none
          else none
        | _ => none
      if let some (lhs, rhs) := eqPair? then
        let la ← extractRowCol? xs[0].fvarId! lhs; let rb ← extractRowCol? xs[1].fvarId! rhs
        if la.isSome && rb.isSome then return (la, rb)
        let lb ← extractRowCol? xs[0].fvarId! rhs; let ra ← extractRowCol? xs[1].fvarId! lhs
        if lb.isSome && ra.isSome then return (lb, ra)
      return (none, none)
    else return (none, none)
  let optStr (o : Option String) : Expr :=
    match o with
    | some s => mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``String) (mkStrLit s)
    | none   => mkApp  (mkConst ``Option.none [Level.zero]) (mkConst ``String)
  return mkApp5 (mkConst ``JoinOn.mk) aTy bTy fnExpr (optStr lCol?) (optStr rCol?)

-- ============================================================================
-- Query Plans (`ScanPlan`, `JoinPlan`) & Compile-Time `.requireIndex`
-- ============================================================================

inductive SortDir where
  | asc | desc
  deriving Repr, BEq, DecidableEq

structure OrderSpec (A : Type) where
  col? : Option String := none
  dir  : SortDir := .asc
  cmp  : A → A → Ordering

structure ScanPlan {V : Type} [Fact V] (table : Table V) where
  pred      : Pred V := Pred.tru
  order?    : Option (OrderSpec (Row V)) := none
  afterId?  : Option (Id V) := none
  limit?    : Option Nat := none

@[reducible] def ScanPlan.isIndexBacked [Fact V] {t : Table V} (p : ScanPlan t) : Bool :=
  (p.afterId?.isSome && p.pred.indexCols.isEmpty) || t.hasIndexPrefix p.pred.indexCols

structure JoinPlan {V W : Type} [Fact V] [Fact W] (leftTable : Table V) (rightTable : Table W) where
  leftPred   : Pred V := Pred.tru
  rightPred  : Pred W := Pred.tru
  on         : JoinOn V W
  order?     : Option (OrderSpec (Row V × Row W)) := none
  limit?     : Option Nat := none

@[reducible] def JoinPlan.isIndexBacked [Fact V] [Fact W] {t1 : Table V} {t2 : Table W} (p : JoinPlan t1 t2) : Bool :=
  let leftOk := t1.hasIndexPrefix p.leftPred.indexCols
  let leftOnOk := match p.on.leftCol? with
    | some lc => lc == "_id" || lc == "_rev" || t1.hasDirectProj lc
    | none => false
  let rightOk := match p.on.rightCol? with
    | some rc => t2.hasIndexPrefix #[rc]
    | none => false
  leftOk && leftOnOk && rightOk

-- ============================================================================
-- Unified Monadic `Query S Out` & `View S In Out`
-- ============================================================================

/-- Unified read-only query algebra over schema `S`. Cannot perform writes by type. -/
inductive BatchKeys (V : Type) where
  | ids (values : Array (Id V))
  | keys {K : Type} (handle : UniqueHandle V K) (values : Array K)

namespace BatchKeys

def columns : BatchKeys V → Array String
  | .ids _ => #["_id"]
  | .keys h _ => h.spec.cols.map (·.1)

def atoms : BatchKeys V → Array (Array SqlAtom)
  | .ids xs => xs.map fun i => #[.int64 (Int64.ofNat i.raw.toNat)]
  | .keys h ks => ks.map h.spec.toAtoms

def rowKey (b : BatchKeys V) (r : Row V) : Array SqlAtom :=
  match b with
  | .ids _ => #[.int64 (Int64.ofNat r.id.raw.toNat)]
  | .keys h _ => h.spec.toAtoms (h.spec.extract r.val)

/-- Restore caller order and duplicates. Nullable keys follow getByKey semantics. -/
def align (b : BatchKeys V) (rows : Array (Row V)) : Array (Option (Row V)) :=
  let index := rows.foldl (init := ({} : Std.TreeMap (Array SqlAtom) (Row V))) fun m r =>
    m.insert (b.rowKey r) r
  b.atoms.map fun k => if k.any SqlAtom.isNull then none else index.get? k

end BatchKeys

inductive Query (S : Schema) : Type → Type 2 where
  | pure {α : Type} (val : α) : Query S α
  | bind {α β : Type} (q : Query S α) (k : α → Query S β) : Query S β
  | get {V : Type} [Fact V] (t : Table V) (h : HasTable t S) (id : Id V) : Query S (Option (Row V))
  | getBy {V K : Type} [Fact V] (t : Table V) (h : HasTable t S) (handle : UniqueHandle V K) (key : K) : Query S (Option (Row V))
  | batch {V : Type} [Fact V] (t : Table V) (h : HasTable t S) (keys : BatchKeys V) : Query S (Array (Option (Row V)))
  | cardinality {V : Type} [Fact V] {t : Table V} (plan : ScanPlan t) (h : HasTable t S) : Query S Nat
  | scan {V : Type} [Fact V] {t : Table V} (plan : ScanPlan t) (h : HasTable t S) : Query S (Array (Row V))
  | joinScan {V W : Type} [Fact V] [Fact W] {t1 : Table V} {t2 : Table W} (plan : JoinPlan t1 t2) (hl : HasTable t1 S) (hr : HasTable t2 S) : Query S (Array (Row V × Row W))
  | leftJoinScan {V W : Type} [Fact V] [Fact W] {t1 : Table V} {t2 : Table W} (plan : JoinPlan t1 t2) (hl : HasTable t1 S) (hr : HasTable t2 S) : Query S (Array (Row V × Option (Row W)))
  | fail {α : Type} (err : DbError) : Query S α

/-- A typed, parameterized, composable view is literally a Lean function returning a `Query`. -/
abbrev View (S : Schema) (In Out : Type) := In → Query S Out

instance : Monad (Query S) where
  pure := Query.pure
  bind := Query.bind

namespace Query

def getRow [Fact V] (t : Table V) [h : HasTableInst t S] (id : Id V) : Query S (Option (Row V)) :=
  Query.get t h.witness id

def getMany [Fact V] (t : Table V) [h : HasTableInst t S] (ids : Array (Id V)) :
    Query S (Array (Option (Row V))) := .batch t h.witness (.ids ids)

def getByMany [Fact V] (t : Table V) [h : HasTableInst t S] (handle : UniqueHandle V K) (keys : Array K) :
    Query S (Array (Option (Row V))) := .batch t h.witness (.keys handle keys)

def getByKey [Fact V] (t : Table V) [h : HasTableInst t S] (handle : UniqueHandle V K) (key : K) : Query S (Option (Row V)) :=
  Query.getBy t h.witness handle key

@[reducible] def fromTable [Fact V] (t : Table V) : ScanPlan t := {}

/-- Conservative static table mask touched by a query (over-approximates dynamic `bind` tails via `TableMask.all`). -/
def mask {S : Schema} : {α : Type} → Query S α → TableMask
  | _, .pure _ => TableMask.empty
  | _, .fail _ => TableMask.empty
  | _, @Query.get _ _ _ t _ _ => TableMask.singleton t.name
  | _, @Query.getBy _ _ _ _ t _ _ _ => TableMask.singleton t.name
  | _, @Query.batch _ _ _ t _ _ => TableMask.singleton t.name
  | _, @Query.cardinality _ _ _ t _ _ => TableMask.singleton t.name
  | _, @Query.scan _ _ _ t _ _ => TableMask.singleton t.name
  | _, @Query.joinScan _ _ _ _ _ t1 t2 _ _ _ => TableMask.ofList [t1.name, t2.name]
  | _, @Query.leftJoinScan _ _ _ _ _ t1 t2 _ _ _ => TableMask.ofList [t1.name, t2.name]
  | _, .bind q _ => TableMask.union (mask q) TableMask.all

/-- Instrument only the executed branches, including the data-dependent tails of bind. -/
def withMask {S : Schema} : {α : Type} → Query S α → Query S (α × TableMask)
  | _, .bind q k => do
    let (a, left) ← withMask q
    let (b, right) ← withMask (k a)
    return (b, left.union right)
  | _, q => do return (← q, q.mask)

end Query

-- ============================================================================
-- Fluent Pipeline Combinators on `ScanPlan` & `JoinPlan`
-- ============================================================================

namespace ScanPlan

@[reducible] def wherePred [Fact V] {t : Table V} (p : ScanPlan t) (pr : Pred V) : ScanPlan t :=
  { p with pred := Pred.and p.pred pr }

@[reducible] def filter [Fact V] {t : Table V} (p : ScanPlan t) (f : Row V → Bool) : ScanPlan t :=
  p.wherePred (Pred.residual f)

@[reducible] def orderByAsc [Fact V] [Ord K] {t : Table V} (p : ScanPlan t) (key : Row V → K) (col? : Option String := none) : ScanPlan t :=
  { p with order? := some { col?, dir := .asc, cmp := fun a b => compare (key a) (key b) } }

@[reducible] def orderByDesc [Fact V] [Ord K] {t : Table V} (p : ScanPlan t) (key : Row V → K) (col? : Option String := none) : ScanPlan t :=
  { p with order? := some { col?, dir := .desc, cmp := fun a b => compare (key b) (key a) } }

@[reducible] def afterId [Fact V] {t : Table V} (p : ScanPlan t) (id : Id V) : ScanPlan t :=
  { p with afterId? := some id }

@[reducible] def limit [Fact V] {t : Table V} (p : ScanPlan t) (n : Nat) : ScanPlan t :=
  { p with limit? := some (min n (p.limit?.getD n)) }

/-- Ascending keyset page, using row ID to disambiguate ties. -/
def pageAfter [Fact V] [Ord K] {t : Table V} (p : ScanPlan t) (key : Row V → K)
    (cursor : Option (K × Id V)) (size : Nat) : ScanPlan t :=
  let plan := (p.orderByAsc key).limit size
  match cursor with
  | none => plan
  | some (k, i) => plan.filter fun r =>
    match compare (key r) k with
    | .lt => false
    | .eq => r.id.raw > i.raw
    | .gt => true

/-- Compile-time gate: refuses to compile unless `p` is backed by a declared index/unique/FK prefix! -/
@[reducible] def requireIndex [Fact V] {t : Table V} (p : ScanPlan t)
    (_h : p.isIndexBacked = true := by dsimp only [ScanPlan.isIndexBacked, ScanPlan.wherePred, ScanPlan.filter, ScanPlan.orderByAsc, ScanPlan.orderByDesc, ScanPlan.afterId, ScanPlan.limit, Query.fromTable, Pred.and, Pred.tru, Pred.residual]; decide) :
    ScanPlan t := p

@[reducible] def join [Fact V] [Fact W] {t : Table V} (p : ScanPlan t) (t2 : Table W) (on : JoinOn V W) : JoinPlan t t2 :=
  { leftPred := p.pred, on }

def rows [Fact V] {t : Table V} (p : ScanPlan t) {S : Schema} [h : HasTableInst t S] : Query S (Array (Row V)) := Query.scan p h.witness
def select [Fact V] {t : Table V} (p : ScanPlan t) (f : Row V → Out) {S : Schema} [h : HasTableInst t S] : Query S (Array Out) := return (← Query.scan p h.witness).map f
def selectM [Fact V] {t : Table V} (p : ScanPlan t) (f : Row V → Query S Out) [h : HasTableInst t S] : Query S (Array Out) := (Query.scan p h.witness) >>= (·.mapM f)
def first [Fact V] {t : Table V} (p : ScanPlan t) {S : Schema} [h : HasTableInst t S] : Query S (Option (Row V)) := return (← Query.scan (p.limit 1) h.witness)[0]?
def existsAny [Fact V] {t : Table V} (p : ScanPlan t) {S : Schema} [h : HasTableInst t S] : Query S Bool := return (← Query.cardinality (p.limit 1) h.witness) != 0
def count [Fact V] {t : Table V} (p : ScanPlan t) {S : Schema} [h : HasTableInst t S] : Query S Nat := Query.cardinality p h.witness
def sumInt [Fact V] {t : Table V} (p : ScanPlan t) (f : Row V → Int) {S : Schema} [h : HasTableInst t S] : Query S Int := return (← Query.scan p h.witness).foldl (fun acc r => acc + f r) 0
def sumNat [Fact V] {t : Table V} (p : ScanPlan t) (f : Row V → Nat) {S : Schema} [h : HasTableInst t S] : Query S Nat := return (← Query.scan p h.witness).foldl (fun acc r => acc + f r) 0
def minBy [Fact V] [Ord K] {t : Table V} (p : ScanPlan t) (f : Row V → K) {S : Schema} [h : HasTableInst t S] : Query S (Option K) :=
  return (← Query.scan p h.witness).foldl (fun acc r => let k := f r; match acc with | none => some k | some cur => if compare k cur == .lt then some k else some cur) none
def maxBy [Fact V] [Ord K] {t : Table V} (p : ScanPlan t) (f : Row V → K) {S : Schema} [h : HasTableInst t S] : Query S (Option K) :=
  return (← Query.scan p h.witness).foldl (fun acc r => let k := f r; match acc with | none => some k | some cur => if compare k cur == .gt then some k else some cur) none

end ScanPlan

namespace JoinPlan

@[reducible] def whereRight [Fact V] [Fact W] {t1 : Table V} {t2 : Table W} (p : JoinPlan t1 t2) (pr : Pred W) : JoinPlan t1 t2 :=
  { p with rightPred := Pred.and p.rightPred pr }

@[reducible] def orderByAsc [Fact V] [Fact W] [Ord K] {t1 : Table V} {t2 : Table W} (p : JoinPlan t1 t2)
    (key : Row V × Row W → K) (col? : Option String := none) : JoinPlan t1 t2 :=
  { p with order? := some { col?, dir := .asc, cmp := fun a b => compare (key a) (key b) } }

@[reducible] def orderByDesc [Fact V] [Fact W] [Ord K] {t1 : Table V} {t2 : Table W} (p : JoinPlan t1 t2)
    (key : Row V × Row W → K) (col? : Option String := none) : JoinPlan t1 t2 :=
  { p with order? := some { col?, dir := .desc, cmp := fun a b => compare (key b) (key a) } }

@[reducible] def limit [Fact V] [Fact W] {t1 : Table V} {t2 : Table W} (p : JoinPlan t1 t2) (n : Nat) : JoinPlan t1 t2 :=
  { p with limit? := some (min n (p.limit?.getD n)) }

/-- Ascending keyset page, using row ID to disambiguate ties. -/
def pageAfter [Fact V] [Ord K] {t : Table V} (p : ScanPlan t) (key : Row V → K)
    (cursor : Option (K × Id V)) (size : Nat) : ScanPlan t :=
  let plan := (p.orderByAsc key).limit size
  match cursor with
  | none => plan
  | some (k, i) => plan.filter fun r =>
    match compare (key r) k with
    | .lt => false
    | .eq => r.id.raw > i.raw
    | .gt => true

/-- Compile-time gate: refuses unindexed join lookups unless `rightTable` indexes `on.rightCol?`! -/
@[reducible] def requireIndex [Fact V] [Fact W] {t1 : Table V} {t2 : Table W} (p : JoinPlan t1 t2)
    (_h : p.isIndexBacked = true := by dsimp only [JoinPlan.isIndexBacked, JoinPlan.whereRight, JoinPlan.orderByAsc, JoinPlan.orderByDesc, JoinPlan.limit, ScanPlan.join, ScanPlan.wherePred, ScanPlan.filter, Query.fromTable, Pred.and, Pred.tru, Pred.residual]; decide) :
    JoinPlan t1 t2 := p

def rows [Fact V] [Fact W] {t1 : Table V} {t2 : Table W} (p : JoinPlan t1 t2) {S : Schema} [hl : HasTableInst t1 S] [hr : HasTableInst t2 S] :
    Query S (Array (Row V × Row W)) := Query.joinScan p hl.witness hr.witness
def leftRows [Fact V] [Fact W] {t1 : Table V} {t2 : Table W} (p : JoinPlan t1 t2) {S : Schema} [hl : HasTableInst t1 S] [hr : HasTableInst t2 S] :
    Query S (Array (Row V × Option (Row W))) := Query.leftJoinScan p hl.witness hr.witness
def select [Fact V] [Fact W] {t1 : Table V} {t2 : Table W} (p : JoinPlan t1 t2) (f : Row V × Row W → Out) {S : Schema} [hl : HasTableInst t1 S] [hr : HasTableInst t2 S] :
    Query S (Array Out) := return (← Query.joinScan p hl.witness hr.witness).map f
def leftSelect [Fact V] [Fact W] {t1 : Table V} {t2 : Table W} (p : JoinPlan t1 t2) (f : Row V × Option (Row W) → Out) {S : Schema} [hl : HasTableInst t1 S] [hr : HasTableInst t2 S] :
    Query S (Array Out) := return (← Query.leftJoinScan p hl.witness hr.witness).map f
def count [Fact V] [Fact W] {t1 : Table V} {t2 : Table W} (p : JoinPlan t1 t2) {S : Schema} [hl : HasTableInst t1 S] [hr : HasTableInst t2 S] :
    Query S Nat := return (← Query.joinScan p hl.witness hr.witness).size

end JoinPlan

-- ============================================================================
-- Pure Reference Evaluator (`World.runQuery`) — Ground Truth for 3-Way Parity
-- ============================================================================

private def applyOrderAndLimit (rows : Array α) (ord? : Option (OrderSpec α)) (tieBreak : α → α → Ordering)
    (limit? : Option Nat) : Array α :=
  let sorted := match ord? with
    | some o => rows.qsort fun a b =>
      match o.cmp a b with
      | .lt => true
      | .gt => false
      | .eq => tieBreak a b == .lt
    | none => rows
  match limit? with
  | some n => sorted.extract 0 (min n sorted.size)
  | none => sorted

/-- Execute any `Query S Out` purely against `World S` (zero IO, deterministic reference semantics). -/
def World.runQuery {S : Schema} (w : World S) : {Out : Type} → Query S Out → Except DbError Out
  | _, .pure a => .ok a
  | _, .fail e => .error e
  | _, .bind q k => do
    let a ← World.runQuery w q
    World.runQuery w (k a)
  | _, @Query.get _ _ _ _ h id => .ok ((w.getStore h).get? id)
  | _, @Query.getBy _ _ _ _ _ h handle key =>
    let atoms := handle.spec.toAtoms key
    if atoms.any SqlAtom.isNull then .ok none
    else .ok ((w.getStore h).toArray.find? fun r => handle.spec.toAtoms (handle.spec.extract r.val) == atoms)
  | _, @Query.batch _ _ _ _ h b =>
    match b with
    | .ids ids => .ok (ids.map (w.getStore h).get?)
    | .keys .. => .ok (b.align (w.getStore h).toArray)
  | _, @Query.cardinality _ _ _ _ p h =>
    let n := (w.getStore h).toArray.foldl (init := 0) fun acc r =>
      if (p.afterId?.all (fun aid => r.id.raw > aid.raw)) && p.pred.eval r then acc + 1 else acc
    .ok (min n (p.limit?.getD n))
  | _, @Query.scan _ _ _ _ p h =>
    let all := (w.getStore h).toArray
    let filtered := all.filter fun r =>
      (match p.afterId? with | some aid => r.id.raw > aid.raw | none => true) && p.pred.eval r
    .ok (applyOrderAndLimit filtered p.order? (fun a b => compare a.id.raw b.id.raw) p.limit?)
  | _, @Query.joinScan _ _ _ _ _ _ _ p hl hr =>
    let ls := (w.getStore hl).toArray.filter p.leftPred.eval
    let rs := (w.getStore hr).toArray.filter p.rightPred.eval
    let pairs := Id.run do
      let mut acc : Array _ := #[]
      for l in ls do
        for r in rs do
          if p.on.eval l r then acc := acc.push (l, r)
      return acc
    let tie := fun (a b : _ × _) => match compare a.1.id.raw b.1.id.raw with | .eq => compare a.2.id.raw b.2.id.raw | o => o
    .ok (applyOrderAndLimit pairs p.order? tie p.limit?)
  | _, @Query.leftJoinScan _ _ _ _ _ _ _ p hl hr =>
    let ls := (w.getStore hl).toArray.filter p.leftPred.eval
    let rs := (w.getStore hr).toArray.filter p.rightPred.eval
    let out := Id.run do
      let mut acc : Array _ := #[]
      for l in ls do
        let mut matched := false
        for r in rs do
          if p.on.eval l r then
            acc := acc.push (l, some r)
            matched := true
        if !matched then acc := acc.push (l, none)
      return acc
    .ok (match p.limit? with | some n => out.extract 0 (min n out.size) | none => out)

def World.runQueryWithMask {S : Schema} (w : World S) (q : Query S Out) :
    Except DbError (Out × TableMask) := w.runQuery q.withMask

end LeanDb
