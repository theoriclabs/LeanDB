import LeanDb.Data
open LeanDb
structure A where x : Nat deriving Fact
structure B where y : Nat deriving Fact
def tA : Table A := Table.create A "a"
def tB : Table B := Table.create B "b"
abbrev SA : Schema := Schema.of [tA]
def bad : Query SA (Array (Row B)) := (Query.fromTable tB).rows
