import LeanDb.Model

/-! # The tickets domain, on the canonical path

`import LeanDb.Model` only: this module is portable (no SQLite, no native code), so the same
declarations compile for the browser. Entities are `deriving Entity`, uniqueness is a
`constraint`, and a ticket's description, a persisted record whose shape evolves, is a
`deriving Versioned` sum. -/

namespace TicketsModel
open LeanDb.Model

inductive Status where
  | backlog | doing | done
  deriving Domain

inductive Priority where
  | low | normal | high | urgent
  deriving Domain

deriving instance BEq for Status, Priority

structure User where
  name : Name
  email : Email
  deriving Entity

constraint User.byEmail : unique email

/-- The first published description: plain text. Frozen: never edited, only superseded. -/
structure DescriptionV1 where
  text : String
  deriving Domain

/-- The current description: markdown and acceptance criteria. -/
structure Description where
  markdown : String
  acceptance : List String
  deriving Domain

deriving instance BEq, Repr for DescriptionV1, Description

/-- Every description ever stored stays readable: `v1` rows written before acceptance criteria
existed decode as `.v1` and read through `latest`. New writes use `StoredDescription.store`
(always the newest version). Adding `v3` means appending a constructor and extending `latest`;
the schema gate refuses any edit to `v1` or `v2`. -/
inductive StoredDescription where
  | v1 (description : DescriptionV1)
  | v2 (description : Description)
  deriving Versioned

/-- Exhaustive: adding `.v3` fails to compile here until it maps forward. -/
def StoredDescription.latest : StoredDescription → Description
  | .v1 d => { markdown := d.text, acceptance := [] }
  | .v2 d => d

structure Ticket where
  title : Title
  status : Status
  priority : Priority
  reporter : Ref User
  assignee : Option (Ref User)
  description : StoredDescription
  deriving Entity

-- Generate `T.insert`, `T.find`, `T.update`, … here, so other modules (the programs) can use them.
entity_operations User
entity_operations Ticket

end TicketsModel
