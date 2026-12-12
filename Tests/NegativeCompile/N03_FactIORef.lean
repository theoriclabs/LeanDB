import LeanDb.Data
open LeanDb
structure BadRef where
  r : IO.Ref Nat
  deriving Fact
