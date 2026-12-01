/- `.byKey c` needs a declared unique constraint: a non-unique `index` names no single row. -/
import LeanDb.Model
open LeanDb.Model

structure Kernel where
  slug : String
  title : String
  deriving Entity
constraint Kernel.bySlug : unique slug
index Kernel.byTitle : title

view% KernelByTitle from Kernel where
  fields := [slug, title]
  page := .byKey byTitle
