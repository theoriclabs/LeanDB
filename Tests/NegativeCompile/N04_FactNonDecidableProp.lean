import LeanDb.Data
open LeanDb
structure BadProp where
  x : Nat
  p : ∃ f : Nat → Nat, f x = 0
  deriving Fact
