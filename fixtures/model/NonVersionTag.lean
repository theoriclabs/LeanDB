/- `deriving Versioned` accepts only the published versions `v1 … vN`, in order, each with one
   explicit payload. A constructor that is not a version tag is rejected. -/
import LeanDb.Model

namespace NonVersionTagFixture
open LeanDb.Model

inductive S where
  | legacy (x : Nat)
  deriving Versioned

end NonVersionTagFixture
