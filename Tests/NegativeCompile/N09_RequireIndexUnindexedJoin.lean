import LeanDb.Data
open LeanDb
structure A where k : String deriving Fact
structure B where ak : String deriving Fact
def tA : Table A := (Table.create A "a") |>.indexCol "k" (·.k)
def tB : Table B := Table.create B "b"
abbrev S : Schema := Schema.of [tA, tB]
def q : Query S (Array (Row A × Row B)) := (Query.fromTable tA) |>.join tB (on% (fun a b => a.val.k == b.val.ak)) |>.requireIndex |>.rows
