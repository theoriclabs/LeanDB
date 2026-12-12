import LeanDb.Data
open LeanDb
structure U where email : String deriving Fact
def tU : Table U := (Table.create U "u") |>.uniqueCol "email" (fun u => u.email.toLower)
abbrev S : Schema := Schema.of [tU]
-- `proj_email` is computed (`toLower`), NOT direct `(·.email)` -> requireIndex MUST reject raw `r.val.email` pushdown!
def q : Query S (Array (Row U)) :=
  (Query.fromTable tU)
    |>.wherePred (where% (fun r => r.val.email == "Alice@Ex.io"))
    |>.requireIndex
    |>.rows
