/- Join aliases are distinct. -/
import LeanDb.Model
open LeanDb.Model

structure Kernel where
  title : String
  deriving Entity

structure Campaign where
  sha : String
  deriving Entity

structure Run where
  kernel : Ref Kernel
  campaign : Ref Campaign
  deriving Entity

view% RunCard from Run where
  join := [k : Kernel on kernel, k : Campaign on campaign]
  fields := [id, title := k.title]
  page := .byId
