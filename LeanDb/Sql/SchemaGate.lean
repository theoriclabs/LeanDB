import LeanDb.Sql.Planner

/-! # `LeanDb.Sql.SchemaGate` — Shared `_leandb_meta` Schema Gate for SQLite & Postgres

On database open:
1. Reads stored `schema_defs_json` from `_leandb_meta` (if present).
2. Runs coinductive `SchemaDiff.check storedDefs S.defs`:
   - Any **breaking** change is refused with `DbError.migrationRequired` (on both writable & `readOnly`).
   - On writable databases, **additive** changes (new tables, new projected columns backfilled from `_val`,
     new indexes/uniques/FK indexes) are applied idempotently and `_leandb_meta` is updated.
-/

namespace LeanDb.Sql

private def metaTableDdl : String :=
  "CREATE TABLE IF NOT EXISTS \"_leandb_meta\" (\"key\" TEXT PRIMARY KEY, \"val\" TEXT NOT NULL)"

private def defsToJsonString (defs : Array TableDef) : String :=
  (Lean.Json.arr (defs.map TableDef.toJson)).compress

def schemaDigest (defs : Array TableDef) : String :=
  (Digest.hashString (defsToJsonString defs)).hex

private def defsFromJsonString (raw : String) : Except DbError (Array TableDef) := do
  let j ← (Lean.Json.parse raw).mapError fun e => DbError.backend "schemagate.invalid_json" e
  let arr ← (j.getArr?).mapError fun e => DbError.backend "schemagate.invalid_json" e
  arr.mapM fun item => (TableDef.fromJson item).mapError fun e => DbError.backend "schemagate.invalid_def" e

def persistSchemaMeta (conn : SqlConn) (defs : Array TableDef) : IO (Except DbError Unit) := do
  let raw := defsToJsonString defs
  let sql := s!"INSERT INTO \"_leandb_meta\" (\"key\", \"val\") VALUES ('schema_defs_json', {ph conn.dialect 1}) ON CONFLICT (\"key\") DO UPDATE SET \"val\" = EXCLUDED.\"val\""
  if let .error e ← conn.exec sql #[.text raw] then return .error e
  conn.exec (sql.replace "schema_defs_json" "schema_digest") #[.text (Digest.hashString raw).hex]

/-- Reject handles that predate a schema change, even from a different process. -/
def guardWriter (conn : SqlConn) (expected : String) (exclusive := false) :
    IO (Except DbError Unit) := do
  let lock := if conn.dialect == .sqlite then "" else if exclusive then " FOR UPDATE" else " FOR SHARE"
  let sql := "SELECT \"val\" FROM \"_leandb_meta\" WHERE \"key\" = 'schema_digest'" ++ lock
  match ← conn.queryRows sql #[] with
  | .error e => return .error e
  | .ok rs =>
    let some #[SqlAtom.text digest] := rs[0]? | return .error (.migrationRequired #["missing schema digest"])
    if digest != expected then
      return .error (.migrationRequired #["schema changed, reopen this database"])
    return .ok ()

private def backfillProjCols (conn : SqlConn) (newCols : Array (String × SqlColType)) :
    (S : Schema) → String → IO (Except DbError Unit)
  | .nil, _ => return .ok ()
  | @Schema.cons _ _ t rest, targetName => do
    if t.name != targetName then backfillProjCols conn newCols rest targetName
    else
      let selSql := s!"SELECT \"_id\", {match conn.dialect with | .sqlite => "\"_val\"" | .postgres => "\"_val\"::text"} FROM {quoteIdent t.name}"
      match ← conn.queryRows selSql #[] with
      | .error e => return .error e
      | .ok rs => do
        for rr in rs do
          let some (SqlAtom.int64 idI) := rr[0]? | return .error (.backend "schemagate.invalid_id" t.name)
          let some (SqlAtom.text valS) := rr[1]? | return .error (.backend "schemagate.invalid_value" t.name)
          let val ← match Fact.fromJsonString valS with | .ok v => pure v | .error e => return .error (.decodeError t.name e)
          let pm := t.extractProj val
          let mut sets : Array String := #[]
          let mut params : Array SqlAtom := #[]
          for (cn, _) in newCols do
            params := params.push (pm.getD cn .null)
            sets := sets.push s!"{colSqlName cn} = {ph conn.dialect params.size}"
          params := params.push (.int64 idI)
          let updSql := s!"UPDATE {quoteIdent t.name} SET {String.intercalate ", " sets.toList} WHERE \"_id\" = {ph conn.dialect params.size}"
          if let .error e ← conn.exec updSql params then return .error e
        return .ok ()

private def readStoredDefs (conn : SqlConn) : IO (Except DbError (Option (Array TableDef))) := do
  let sql := "SELECT \"val\" FROM \"_leandb_meta\" WHERE \"key\" = 'schema_defs_json'"
  match ← conn.queryRows sql #[] with
  | .error e => return .error e
  | .ok rs =>
    match rs[0]? with
    | none => return .ok none
    | some r0 =>
      match r0[0]? with
      | some (SqlAtom.text raw) => return (some <$> defsFromJsonString raw)
      | _ => return .error (.backend "schemagate.corrupt" "non-text schema_defs_json")

/-- Run the startup schema gate for `S` on `conn` (writable or `readOnly`). -/
def runSchemaGate (conn : SqlConn) (S : Schema) (readOnly : Bool) : IO (Except DbError Unit) := do
  if let .error e := S.validate then return .error e
  let liveDefs := S.defs
  if !readOnly then
    if let .error e ← conn.execDdl metaTableDdl then return .error e
  let stored? ← match ← readStoredDefs conn with | .ok o => pure o | .error e => return .error e
  match stored? with
  | none =>
    if readOnly then
      return .error (.migrationRequired #["read-only database has no _leandb_meta schema registry"])
    match ← conn.queryRows "SELECT 1 FROM \"_leandb_meta\" LIMIT 1" #[] with
    | .error e => return .error e
    | .ok rows =>
      if !rows.isEmpty then return .error (.migrationRequired #["missing schema registry entry"])
    -- Fresh database: create all tables, indexes, and write `_leandb_meta`
    for td in liveDefs do
      if let .error e ← conn.execDdl (createTableDdl conn.dialect td) then return .error e
      for idx in createIndexDdls conn.dialect td do
        if let .error e ← conn.execDdl idx then return .error e
    persistSchemaMeta conn liveDefs
  | some oldDefs =>
    if !readOnly then
      if let .error e ← guardWriter conn (schemaDigest oldDefs) true then return .error e
    let diff := SchemaDiff.check oldDefs liveDefs
    if !diff.isCompatible then
      return .error (.migrationRequired diff.breaking)
    if readOnly then
      -- Read-only cannot apply additive DDL if tables or projected columns are missing on disk
      for td in liveDefs do
        match oldDefs.find? (·.name == td.name) with
        | none => return .error (.migrationRequired #[s!"read-only database missing table '{td.name}'"])
        | some oldTd =>
          for (cn, _) in td.projCols do
            if !oldTd.projCols.any (·.1 == cn) then
              return .error (.migrationRequired #[s!"read-only database missing projected column '{td.name}.proj_{cn}'"])
      return .ok ()
    if defsToJsonString oldDefs == defsToJsonString liveDefs then return .ok ()
    -- Apply additive tables, projected columns (with backfill), and indexes idempotently
    for td in liveDefs do
      match oldDefs.find? (·.name == td.name) with
      | none =>
        if let .error e ← conn.execDdl (createTableDdl conn.dialect td) then return .error e
        for idx in createIndexDdls conn.dialect td do
          if let .error e ← conn.execDdl idx then return .error e
      | some oldTd =>
        let mut addedCols : Array (String × SqlColType) := #[]
        for (cn, ct) in td.projCols do
          if !oldTd.projCols.any (·.1 == cn) then
            let ddl := s!"ALTER TABLE {quoteIdent td.name} ADD COLUMN {colSqlName cn} {sqlTypeOf conn.dialect ct}"
            if let .error e ← conn.execDdl ddl then return .error e
            addedCols := addedCols.push (cn, ct)
        if !addedCols.isEmpty then
          if let .error e ← backfillProjCols conn addedCols S td.name then return .error e
        for idx in createIndexDdls conn.dialect td do
          if let .error e ← conn.execDdl idx then return .error e
    persistSchemaMeta conn liveDefs

end LeanDb.Sql
