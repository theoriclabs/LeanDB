import LeanDb.Model

open LeanDb.Model

structure Document where
  labels : List String
  deriving Entity

-- A Wire codec alone grants no query evidence for an opaque stored value.
def countLabels : Query Nat :=
  Query.queryCount (T := Document) [.on Document.labelsPath (.eq ["private"])]
