import LeanDb.Data
open LeanDb
structure A where
  k : String
  tag : String
  deriving Fact
structure B where ak : String deriving Fact
def tA : Table A := (Table.create A "a") |>.indexCol "k" (·.k)
def tB : Table B := (Table.create B "b") |>.indexCol "ak" (·.ak)
abbrev S : Schema := Schema.of [tA, tB]
-- `tB.ak` IS indexed, but `tA.tag` is NOT indexed -> JoinPlan.requireIndex MUST reject!
def q : Query S (Array (Row A × Row B)) :=
  (Query.fromTable tA)
    |>.wherePred (where% (fun a => a.val.tag == "hot"))
    |>.join tB (on% (fun a b => a.val.k == b.val.ak))
    |>.requireIndex
    |>.rows
