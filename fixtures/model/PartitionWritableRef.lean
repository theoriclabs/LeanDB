/- A `Ref` may cross partitions only into a `.readOnly` one: read-only evidence never points
into a writable partition (its rows are seeded, never written by published operations). -/
import LeanDb.Model
open LeanDb.Model

partition% Evidence as "evidence" (published := .readOnly)
partition% UserData as "app"

namespace UserData
structure Profile where
  handle : String
  deriving Entity
end UserData

namespace Evidence
structure Benchmark where
  title : String
  author : Ref UserData.Profile
  deriving Entity
end Evidence
