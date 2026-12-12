import LeanDb.Data
open LeanDb
structure Rec where
  a : String
  b : String
  c : Int
  deriving Fact
def t : Table Rec := (Table.create Rec "r") |>.index "idx_abc" (KeySpec.cols3 "a" (·.a) "b" (·.b) "c" (·.c))
abbrev S : Schema := Schema.of [t]
def q : Query S (Array (Row Rec)) := (Query.fromTable t) |>.wherePred (where% (fun r => r.val.a == "x" && r.val.c > 0)) |>.requireIndex |>.rows
