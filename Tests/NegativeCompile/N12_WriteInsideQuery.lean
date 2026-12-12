import LeanDb.Data
open LeanDb
structure A where x : Nat deriving Fact
def tA : Table A := Table.create A "a"
abbrev S : Schema := Schema.of [tA]
def bad : Query S Unit := do
  let _ ← Tx.insert! tA { x := 1 }
  return ()
