/- `requireIndex := true`: the static `where` columns and every present filter, in any order,
followed by the order column, must be a prefix of a declared index. `(status, kind, score)`
is not one: the declared index leads with `kind` and orders by `createdAt`. -/
import LeanDb.Model
open LeanDb.Model

inductive Status where
  | active | closed
  deriving Domain

structure Ticket where
  status : Status
  kind : String
  score : Nat
  createdAt : Nat
  deriving Entity
index Ticket.byKind : (kind, status, createdAt)

view% OpenTickets from Ticket where
  fields := [id, kind, score]
  where := [status == .active]
  filterBy := [kind : String]
  orderBy := [score]
  defaultOrder := .desc .score
  page := .cursor (defaultLimit := 10, maxLimit := 50)
  requireIndex := true
