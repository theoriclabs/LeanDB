/- A published version is never reshaped. `BodyV1` gained a field in place; everything else is
   the declaration of `TestsModel/VersionedTypes.lean`, whose shape is frozen below (the same
   snapshot `TestsModel/Versioned.lean` checks). The compile-time gate refuses the edit. -/
import LeanDb.Native

namespace VersionedFixture
open LeanDb.Model

structure BodyV1 where
  text : String
  lang : String
  deriving Domain

inductive Format where
  | plain | markdown
  deriving Domain

structure Body where
  text : String
  format : Format
  tags : List String
  deriving Domain

inductive StoredBody where
  | v1 (body : BodyV1)
  | v2 (body : Body)
  deriving Versioned

versioned_snapshot% StoredBody := "versioned:v1=96a07ec07e5a87fb,v2=0d8470355df3e327"

end VersionedFixture
