/- Projected names are unique: `title := k.title` and the base column `title` collide. -/
import LeanDb.Model
open LeanDb.Model

structure Kernel where
  title : String
  deriving Entity

structure Run where
  kernel : Ref Kernel
  title : String
  deriving Entity

view% RunCard from Run where
  join := [k : Kernel on kernel]
  fields := [id, title, title := k.title]
  page := .byId
