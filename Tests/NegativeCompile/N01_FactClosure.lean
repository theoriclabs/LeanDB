import LeanDb.Data
open LeanDb
structure BadClosure where
  fn : Nat → Nat
  deriving Fact
