/- The projection is the security boundary: a server-only column (no `Wire`) can never be a
view field. -/
import LeanDb.Model
open LeanDb.Model

structure Account where
  email : Email
  hash : PasswordHash
  deriving Entity

view% AccountCard from Account where
  fields := [id, email, hash]
  page := .byId
