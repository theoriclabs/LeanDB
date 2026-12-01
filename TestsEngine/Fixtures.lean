import LeanDb

/-! Shared engine-test fixtures: the `check` helper, the `Author`/`Book`/`Marker`/
`Quoted`/`Profile` entities and `schema`, explicit table names, and the
`@[leandb_table]` refusals. -/

open LeanDb

def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw <| IO.userError s!"FAIL: {message}"

/-! ## Fixtures -/

structure Author where
  name : String
  age : Nat
  deriving Repr, LeanDb.Entity

structure Book where
  title : String
  author : Ref Author
  rating : Option Float
  deriving Repr, LeanDb.Entity

structure Marker where
  deriving Repr, LeanDb.Entity

/-- A column name with an embedded quote — legal as a Lean field under
    guillemets, legal SQL inside a quoted identifier, and the one name
    where the DDL's quoting and the plan renderer's quoting could disagree. -/
structure Quoted where
  «a"b» : Int64
deriving Repr, LeanDb.Entity

/-- LDB-14 fixture: two TEXT columns and a `(tenant, username)` index
    declared `COLLATE NOCASE` — the shape SQLite needs to serve a pushed
    `prefix` (`LIKE 'x%' ESCAPE '\'`) as an index range. -/
structure Profile where
  tenant : String
  username : String
  deriving Repr, LeanDb.Entity

instance : Indexes Profile where
  indexes := #[{ columns := #["tenant", "username"], collate := some .nocase }]

def schema : List TableSpec := [Entity.spec Author, Entity.spec Book]

namespace NamedTables

structure Entry where
  value : String
  deriving LeanDb.Inline

@[leandb_table "workspace_snapshot"]
structure A.Snapshot where
  title : String
  entries : List Entry
  deriving LeanDb.Entity

@[leandb_table "session_snapshot"]
structure B.Snapshot where
  workspace : Ref A.Snapshot
  deriving LeanDb.Entity

end NamedTables

/-- error: @[leandb_table]: LeanDb.Entity Author already exists. Declare the table name before deriving the entity. -/
#guard_msgs in
attribute [leandb_table "renamed_author"] Author

/-- error: @[leandb_table]: table name must be nonempty and contain no NUL -/
#guard_msgs in
@[leandb_table ""]
structure EmptyTableName where
  value : String

/-- error: @[leandb_table]: table name '_LEANDB_reserved' uses a reserved prefix -/
#guard_msgs in
@[leandb_table "_LEANDB_reserved"]
structure ReservedTableName where
  value : String
