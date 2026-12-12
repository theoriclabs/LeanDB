import LeanDb.Data
open LeanDb
structure A where x : Nat deriving Fact
structure B where y : Nat deriving Fact
def tA : Table A := Table.create A "a"
def tB : Table B := Table.create B "b"
abbrev S : Schema := Schema.of [tA, tB]
def bad (bid : RowId B) : Query S (Option (Row A)) := Query.getRow tA bid
