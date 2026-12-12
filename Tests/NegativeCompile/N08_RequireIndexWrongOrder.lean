import LeanDb.Data
open LeanDb
structure Rec where
  a : String
  b : String
  deriving Fact
def t : Table Rec := (Table.create Rec "r") |>.index "idx_ab" (KeySpec.cols2 "a" (·.a) "b" (·.b))
abbrev S : Schema := Schema.of [t]
def q : Query S (Array (Row Rec)) := (Query.fromTable t) |>.wherePred (where% (fun r => r.val.b == "y" && r.val.a == "x")) |>.requireIndex |>.rows
