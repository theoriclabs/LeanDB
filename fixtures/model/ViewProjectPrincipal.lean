/- `principal := owner` binds the owner column from the actor. It is filtered on and never
projected, even when its type could be serialized. -/
import LeanDb.Model
open LeanDb.Model

structure Note where
  owner : String
  body : String
  deriving Entity

view% MyNote from Note where
  fields := [id, body, owner]
  principal := owner
  page := .byId
