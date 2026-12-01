import TicketsModel.Programs
import LeanDb.Native

/-! # The SQLite schema

`native_schema%` derives the tables, the unique index and the evidence the programs need from
the model declarations; nothing is declared twice. The versioned description is one JSON TEXT
column whose shape (`versioned:v1=…,v2=…`) the schema gate checks: appending `v3` later is a
restamp, editing `v1` or `v2` is refused (`gate.versioned_tag_changed`). -/

namespace TicketsModel

native_schema% TicketsSchema := User, Ticket

abbrev Storage := LeanDb.Native.storageResources TicketsSchema

end TicketsModel
