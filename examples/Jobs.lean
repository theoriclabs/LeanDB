import LeanDb

/-! # Example 3: Jobs — Recursive `FnOp` AST, Self-FKs, & 0-Poll Queue -/

namespace Examples.Jobs

open LeanDb

inductive FnOp where
  | const (val : Float)
  | add (a b : FnOp)
  | compose (steps : Array FnOp)
  | cond (pred : Bool) (t f : FnOp)
  deriving Repr, BEq, Fact

structure Formula where
  slug     : String
  parentId : Option RawId
  body     : FnOp
  status   : String
  owner    : Option String := none
  deriving Repr, BEq, Fact

def formulas : Table Formula :=
  (Table.create Formula "formulas")
    |>.uniqueCol "slug" (·.slug)
    |>.indexCol "status" (·.status)
    |>.fkSelf "parentId" (·.parentId)

def fnBySlug : UniqueHandle Formula String :=
  formulas.handleOf "uq_slug" (KeySpec.col "slug" (·.slug))

abbrev JobsSchema : Schema := Schema.of [formulas]

/-- Indexed scan of queued `Formula` jobs ready for worker execution. -/
def queuedFnPlan : ScanPlan formulas :=
  (Query.fromTable formulas)
    |>.wherePred (where% (fun r => r.val.status == "queued"))
    |>.requireIndex

/-- Claim the next queued `Formula` job atomically via `Queue.claimNext`. -/
def claimNextJob (workerName : String) : Tx JobsSchema (Option (Row Formula)) :=
  Queue.claimNext queuedFnPlan fun r => { r.val with status := "running", owner := some workerName }

/-- Event-driven 0-poll worker loop step powered by `Queue.awaitClaim`. -/
def awaitNextJob (db : Database JobsSchema) (workerName : String) (timeoutMs : Nat := 5000) :
    IO (Except DbError (Option (Row Formula))) :=
  Queue.awaitClaim db queuedFnPlan (fun r => { r.val with status := "running", owner := some workerName }) timeoutMs

end Examples.Jobs
