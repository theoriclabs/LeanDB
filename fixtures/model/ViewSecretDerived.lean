/- A `derived` input is in the read set and gets the same checks as a field: a server-only
column (no `Wire`) cannot feed a derived column either, even one that never serializes it. -/
import LeanDb.Model
open LeanDb.Model

structure Account where
  email : Email
  hash : PasswordHash
  deriving Entity

def hasSecret (_ : PasswordHash) : Bool := true

view% AccountCard from Account where
  fields := [id, email]
  derived := [secured := hasSecret hash]
  page := .byId
