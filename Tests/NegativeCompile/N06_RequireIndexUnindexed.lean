import LeanDb.Data
open LeanDb
structure Rec where
  a : String
  b : String
  deriving Fact
def t : Table Rec := (Table.create Rec "r") |>.indexCol "a" (·.a)
abbrev S : Schema := Schema.of [t]
def q : Query S (Array (Row Rec)) := (Query.fromTable t) |>.wherePred (where% (fun r => r.val.b == "x")) |>.requireIndex |>.rows
