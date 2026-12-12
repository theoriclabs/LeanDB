import LeanDb

/-! # Example 1: Quality — Verified batch Facts (`Fin 8`, Subtypes, Erased Proofs) -/

namespace Examples.Quality

open LeanDb

def validLotCode (op : String) : Bool :=
  !op.isEmpty && op.length ≤ 32

structure SampleBatch where
  target : String
  lotCode : String
  grade  : Fin 8
  samples : { vs : Array Nat // vs.size ≥ 32 }
  wf     : validLotCode lotCode = true
  notes : Array String := #[]
  deriving Fact

structure Probe where
  target : String
  lotCode : String
  status : String
  deriving Repr, BEq, Inhabited, Fact

structure Receipt where
  batchId : RowId SampleBatch
  verified  : Bool
  digest    : Digest
  deriving Repr, BEq, Fact

def batches : Table SampleBatch :=
  (Table.create SampleBatch "batches")
    |>.unique "uq_target_lotCode" (KeySpec.cols2 "target" (·.target) "lotCode" (·.lotCode))
    |>.indexCol "target" (·.target)

def batchTargetLotCode : UniqueHandle SampleBatch (String × String) :=
  batches.handleOf "uq_target_lotCode" (KeySpec.cols2 "target" (·.target) "lotCode" (·.lotCode))

def probes : Table Probe :=
  (Table.create Probe "probes")
    |>.index "idx_target_status" (KeySpec.cols2 "target" (·.target) "status" (·.status))

def receipts : Table Receipt :=
  (Table.create Receipt "receipts")
    |>.fk "batchId" (·.batchId) batches

abbrev QualitySchema : Schema := Schema.of [batches, probes, receipts]

structure TargetCoverage where
  target       : String
  factCount    : Nat
  verifiedHits : Nat
  openProbes   : Nat
  deriving Repr, BEq

/-- Indexed, typed view summarizing verified batch coverage for a factory. -/
def targetCoverageView : View QualitySchema String TargetCoverage := fun tgt => do
  let facts ← (Query.fromTable batches)
    |>.wherePred (where% (fun r => r.val.target == tgt))
    |>.requireIndex
    |>.rows
  let verifiedPairs ← (Query.fromTable batches)
    |>.wherePred (where% (fun r => r.val.target == tgt))
    |>.join receipts (on% (fun f rc => f.id == rc.val.batchId))
    |>.requireIndex
    |>.whereRight (where% (fun rc => rc.val.verified == true))
    |>.count
  let openCount ← (Query.fromTable probes)
    |>.wherePred (where% (fun p => p.val.target == tgt && p.val.status == "open"))
    |>.requireIndex
    |>.count
  return { target := tgt, factCount := facts.size, verifiedHits := verifiedPairs, openProbes := openCount }

def mkValidSamples (base : Nat) : { vs : Array Nat // vs.size ≥ 32 } :=
  ⟨(List.range 32).toArray.map (· + base), by simp⟩

end Examples.Quality
