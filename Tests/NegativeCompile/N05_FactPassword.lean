import LeanDb.Data
open LeanDb
structure BadSecret where
  pw : Ontology.Password
  deriving Fact
