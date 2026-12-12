import LeanDb.Data
open LeanDb
structure BadIO where
  act : IO Unit
  deriving Fact
