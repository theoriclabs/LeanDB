import TicketsModel.Domain

/-! # Programs

Ordinary `DB` (read-write) and `Query` (read-only) programs over the domain. They run unchanged
in memory (`LeanDb.Model.Memory`), on SQLite (`LeanDb.Native`) and on PostgreSQL
(`LeanDb.Postgres`); `derive_requirements` generalizes each one over the storage it needs. -/

namespace TicketsModel
open LeanDb.Model

def register (name : Name) (email : Email) : DB (Except User.Conflict (Ref User)) :=
  User.insert { name, email }

def openTicket (reporter : Ref User) (title : Title) (priority : Priority)
    (description : Description) : DB (Ref Ticket) :=
  Ticket.insert { title, status := .backlog, priority, reporter, assignee := none,
                  description := StoredDescription.store description }

/-- Assign a ticket and start it; `false` when the ticket does not exist. -/
def assign (ticket : Ref Ticket) (user : Ref User) : DB Bool := do
  let some row ← Ticket.find ticket | return false
  Ticket.update row { row.toTicket with assignee := some user, status := .doing }
  return true

/-- The open tickets assigned to `user`, most urgent first. -/
def queueOf (user : Ref User) : Query (List String) := do
  let rank : Priority → Nat := fun | .urgent => 0 | .high => 1 | .normal => 2 | .low => 3
  let tickets := (← Ticket.select).filter fun t => t.assignee == some user && t.status != .done
  return (tickets.mergeSort fun a b => rank a.priority ≤ rank b.priority).map (·.title.value)

/-- The current description, whichever version it was stored as. -/
def describe (ticket : Ref Ticket) : Query (Option Description) := do
  return (← Ticket.find ticket).map (·.description.latest)

derive_requirements register, openTicket, assign, queueOf, describe

end TicketsModel
