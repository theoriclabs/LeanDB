import LeanDb.Postgres.Schema
import LeanDb.Typed.Gate

/-! # PostgreSQL migrations

The startup gate shares LeanDB's classification, snapshots, and migration
declarations. PostgreSQL executes the physical changes using transactional
DDL. A declared versioned transform rewrites columns in place, preserving
row identities and identity sequences.
-/

namespace LeanDb.Postgres

private abbrev Transform := TableSpec → TableSpec → Array Col → Except String (Array Col)
private abbrev Transforms := List (String × Transform)
private abbrev Fills := List (String × List (String × Col))

private def dropConstraint (table name : String) : PgM Unit :=
  execUnit s!"ALTER TABLE {quoteIdent table} DROP CONSTRAINT {quoteIdent name}"

private def findCol (table : TableSpec) (name : String) : Option ColumnSpec :=
  table.columns.find? (·.name == name)

private def findTable (specs : List TableSpec) (name : String) : Option TableSpec :=
  specs.find? (·.name == name)

private def retainsIndex (old new : TableSpec) (index : IndexSpec) : Bool :=
  new.indexes.contains index &&
    Schema.nullsNotDistinct old index == Schema.nullsNotDistinct new index

/-- Acquire all table locks in one order before checking data or writing
    DDL. Ordinary transactions cannot change rows between those steps. -/
private def lockTables (specs : List TableSpec) : PgM Unit := do
  let names := (specs.map (·.name)).mergeSort
  unless names.isEmpty do
    execUnit s!"LOCK TABLE {String.intercalate ", " (names.map quoteIdent)} IN ACCESS EXCLUSIVE MODE"

private def dropChangedConstraints (old : TableSpec) (new : Option TableSpec) (rewrite : Bool) :
    PgM Unit := do
  for c in old.columns do
    let updated := new >>= (findCol · c.name)
    if c.enum.isSome || c.enumSet.isSome then
      let stays := updated.any fun n => n.enum == c.enum && n.enumSet == c.enumSet
      unless !rewrite && stays do dropConstraint old.name (Schema.checkName old.name c.name)
    if c.fkTable.isSome then
      let stays := updated.any fun n => n.fkTable == c.fkTable && n.cascade == c.cascade
      unless !rewrite && stays do dropConstraint old.name (Schema.fkName old.name c.name)
  if let some new := new then
    for ix in old.indexes do
      unless !rewrite && retainsIndex old new ix do
        execUnit s!"DROP INDEX {quoteIdent (Schema.indexName old.name ix)}"
    let newFkCols := (Schema.fkIndexes new).map (·.name)
    for c in Schema.fkIndexes old do
      unless !rewrite && newFkCols.contains c.name do
        execUnit s!"DROP INDEX {quoteIdent (Schema.fkIndexName old.name c.name)}"

private def addChangedConstraints (old : Option TableSpec) (new : TableSpec) (rewrite : Bool) :
    PgM Unit := do
  for c in new.columns do
    let previous := old >>= (findCol · c.name)
    let sameCheck := previous.any fun p => p.enum == c.enum && p.enumSet == c.enumSet
    unless !rewrite && sameCheck do
      if let some sql := Schema.checkDdl new.name c then execUnit sql
    let sameFk := previous.any fun p => p.fkTable == c.fkTable && p.cascade == c.cascade
    unless !rewrite && sameFk do
      if let some sql := Schema.fkDdl new.name c then execUnit sql
  for ix in new.indexes do
    unless !rewrite && old.any (fun prior => retainsIndex new prior ix) do
      execUnit (Schema.indexDdl new ix)
  let oldFkCols := (old.map Schema.fkIndexes).getD #[] |>.map (·.name)
  for c in Schema.fkIndexes new do
    unless !rewrite && oldFkCols.contains c.name do
      execUnit (Schema.fkIndexDdl new.name c.name)

private def alterColumn (table column change : String) : PgM Unit :=
  execUnit s!"ALTER TABLE {quoteIdent table} ALTER COLUMN {quoteIdent column} {change}"

private def alterColumns (old new : TableSpec) (fills : List (String × Col)) (rewrite : Bool) :
    PgM Unit := do
  let table := quoteIdent new.name
  for c in old.columns do
    unless (findCol new c.name).isSome do
      execUnit s!"ALTER TABLE {table} DROP COLUMN {quoteIdent c.name}"
  for c in new.columns do
    match findCol old c.name with
    | none =>
        let staged := rewrite || (fills.lookup c.name).isSome
        let col := if staged then { c with nullable := true, dflt := none } else c
        execUnit s!"ALTER TABLE {table} ADD COLUMN {Schema.columnDdl col}"
    | some prev =>
        if prev.sqlType != c.sqlType then
          if prev.dflt.isSome then alterColumn new.name c.name "DROP DEFAULT"
          unless prev.nullable do alterColumn new.name c.name "DROP NOT NULL"
          -- A typed transform consumes the original column values before
          -- this step and supplies every replacement value afterwards.
          alterColumn new.name c.name
            s!"TYPE {Schema.columnType c.sqlType} USING NULL::{Schema.sqlType c.sqlType}"
        else if !prev.nullable && c.nullable then
          alterColumn new.name c.name "DROP NOT NULL"

private def finishColumns (old new : TableSpec) (fills : List (String × Col)) (rewrite : Bool) :
    PgM Unit := do
  for c in new.columns do
    let previous := findCol old c.name
    let staged := match previous with
      | some p => p.sqlType != c.sqlType
      | none => rewrite || (fills.lookup c.name).isSome
    if staged || previous.any (·.dflt != c.dflt) then
      let change := c.dflt.elim "DROP DEFAULT" (fun v => "SET DEFAULT " ++ Schema.literal v)
      alterColumn new.name c.name change
    if !c.nullable && (staged || previous.any (·.nullable)) then
      alterColumn new.name c.name "SET NOT NULL"

private def transformedRows (old new : TableSpec) (run : Transform) : PgM (Array (Int64 × Array Col)) := do
  let cols := String.intercalate ", " ("id" :: old.columns.toList.map (quoteIdent ·.name))
  let types := #[SqlType.integer] ++ old.columns.map (·.sqlType)
  let rows ← query s!"SELECT {cols} FROM {quoteIdent old.name} ORDER BY id"
  rows.mapM fun row => do
    let id ← liftExcept (row.getAs 0)
    let subject := s!"row {id} of {String.quote old.name}"
    let cols ← liftExcept (row.toColsFor types)
    let vals ← liftExcept ((run old new (cols.extract 1 cols.size)).mapError (PgError.decode subject))
    unless vals.size == new.columns.size do
      throw (.decode subject s!"transform produced {vals.size} columns, expected {new.columns.size}")
    return (id, vals)

/-- Drop affected constraints, lower the logical changes into DDL, then
    install constraints against the final table contents. Foreign keys
    are handled as a separate phase, including cyclic references. -/
private def applyDelta (old new : List TableSpec) (fills : Fills) (transforms : Transforms) :
    PgM Unit := do
  for table in old do
    dropChangedConstraints table (findTable new table.name) ((transforms.lookup table.name).isSome)
  for table in old do
    unless (findTable new table.name).isSome do
      execUnit s!"DROP TABLE {quoteIdent table.name}"
  for table in new do
    let some prior := findTable old table.name | execUnit (Schema.tableDdl table); continue
    let names := quoteIdent table.name
    let replacements := transforms.lookup table.name
    let filled := (fills.lookup table.name).getD []
    let rows ← replacements.elim (pure #[]) (transformedRows prior table)
    alterColumns prior table filled replacements.isSome
    for (column, value) in filled do
      execUnit s!"UPDATE {names} SET {quoteIdent column} = $1" #[Schema.param value]
    let assignments := String.intercalate ", " <| table.columns.toList.zipIdx.map fun (c, i) =>
      s!"{quoteIdent c.name} = ${i + 2}"
    unless assignments.isEmpty do
      for (id, vals) in rows do
        execUnit s!"UPDATE {names} SET {assignments} WHERE id = $1" (#[.int64 id] ++ vals.map Schema.param)
    finishColumns prior table filled replacements.isSome
  for table in new do
    addChangedConstraints (findTable old table.name) table ((transforms.lookup table.name).isSome)

private def journal (schema : String) (before : Schema.Snapshot) (after : List TableSpec)
    (version : Nat) (steps notes names : List String) : PgM MigrateReport := do
  let log := Schema.qualified schema "_leandb_migrations"
  let applied := Schema.qualified schema "_leandb_applied_migrations"
  let fingerprint := LeanDb.fingerprint after
  execUnit s!"CREATE TABLE IF NOT EXISTS {log} (idx BIGINT GENERATED BY DEFAULT AS IDENTITY PRIMARY KEY, \
    steps TEXT NOT NULL, fingerprint TEXT NOT NULL, from_version BIGINT NOT NULL, \
    to_version BIGINT NOT NULL, note TEXT NOT NULL, applied_at TIMESTAMPTZ NOT NULL DEFAULT CURRENT_TIMESTAMP)"
  execUnit s!"INSERT INTO {log} (steps, fingerprint, from_version, to_version, note) VALUES ($1, $2, $3, $4, $5)"
    #[.text (Lean.toJson steps).compress, .text fingerprint, .nat before.version, .nat version, .text (String.intercalate "\n" notes)]
  unless names.isEmpty do
    execUnit s!"CREATE TABLE IF NOT EXISTS {applied} (idx BIGINT GENERATED BY DEFAULT AS IDENTITY PRIMARY KEY, \
      name TEXT NOT NULL, from_fingerprint TEXT NOT NULL, to_fingerprint TEXT NOT NULL, \
      from_version BIGINT NOT NULL, to_version BIGINT NOT NULL, \
      applied_at TIMESTAMPTZ NOT NULL DEFAULT CURRENT_TIMESTAMP)"
    for name in names do
      execUnit s!"INSERT INTO {applied} (name, from_fingerprint, to_fingerprint, from_version, to_version) \
        VALUES ($1, $2, $3, $4, $5)"
        #[.text name, .text before.fingerprint, .text fingerprint, .nat before.version, .nat version]
  Schema.stamp schema after version
  return { applied := steps, notes, fingerprint, fromVersion := some before.version, toVersion := some version }

namespace Gate

open LeanDb.Gate (DuplicateGroup Finding Status Outcome Plan Target)

/-- Project the old rows into the new key space before comparing them,
    with the same collation, default/fill, NULL and partial-index rules
    as the index that will be installed. -/
private def duplicateGroups (old new : TableSpec) (ix : IndexSpec) (fills : List (String × Col)) :
    PgM (List DuplicateGroup) := do
  let mut params : Array PgParam := #[]
  let mut projected := ["id"]
  for col in new.columns do
    let name := quoteIdent col.name
    if (findCol old col.name).isSome then
      projected := projected ++ [name]
    else
      let val := (fills.lookup col.name).getD (col.dflt.getD .null)
      params := params.push (Schema.param val)
      let cast := s!"CAST(${params.size} AS {Schema.sqlType col.sqlType})"
      let cast := if col.sqlType == .text then cast ++ " COLLATE pg_catalog.\"C\"" else cast
      projected := projected ++ [s!"{cast} AS {name}"]
  let keys := ix.columns.toList.zipIdx.map fun (c, i) => (c, s!"k{i}")
  let aliases := String.intercalate ", " (keys.map (·.2))
  let terms := String.intercalate ", " <| keys.map fun (c, alias) =>
    s!"{Schema.indexKey new ix c} AS {alias}"
  let predicate := ix.partialWhere.elim "" (fun expr => " WHERE " ++ expr)
  let nonNull := if Schema.nullsNotDistinct new ix then "" else
    " WHERE " ++ String.intercalate " AND " (keys.map (fun (_, alias) => alias ++ " IS NOT NULL"))
  let rows ← query s!"WITH projected AS (SELECT {String.intercalate ", " projected} FROM {quoteIdent old.name}), \
    keyed AS (SELECT id, {terms} FROM projected{predicate}) \
    SELECT id, gid, {aliases} FROM (SELECT id, {aliases}, COUNT(*) OVER w AS n, MIN(id) OVER w AS gid \
      FROM keyed{nonNull} WINDOW w AS (PARTITION BY {aliases})) AS groups WHERE n > 1 ORDER BY gid, id" params
  let mut groups : Array (Int64 × DuplicateGroup) := #[]
  for row in rows do
    let id ← liftExcept (row.getAs 0)
    let gid ← liftExcept (row.getAs 1)
    match groups.back? with
    | some (prev, g) =>
        if prev == gid then
          groups := groups.pop.push (gid, { g with rows := id :: g.rows })
          continue
    | none => pure ()
    let key ← keys.zipIdx.mapM fun ((column, _), i) => do
      let some value := row.get? (i + 2) | throw (.decode column "duplicate preflight did not return the key")
      let ty := ((findCol new column).map (·.sqlType)).getD .integer
      let value ← liftExcept ((value.toColFor ty).mapError (PgError.decode column))
      return (column, value)
    groups := groups.push (gid, { key, rows := [id] })
  return groups.toList.map (fun (_, g) => { g with rows := g.rows.reverse })

private def runPreflights (old : List TableSpec) (target : Target) (diff : LeanDb.Gate.Diff)
    (migrations : List SchemaMigration) : PgM (List Finding × List String × List String) := do
  let mut findings : List Finding := []
  let mut checked : List String := []
  let mut used := diff.used
  for (prior, table, ix) in diff.uniques do
    let groups ← duplicateGroups prior table ix ((diff.fills.toList.lookup table.name).getD [])
    let entity := target.entity table.name
    let index := ix.resolvedName table.name
    if groups.isEmpty then checked := checked ++ [s!"{entity} unique {index}: no existing rows collide"]
    else findings := findings ++ [.duplicates entity table.name index ix.columns groups]
  for migration in migrations do
    for change in migration.changes do
      let .preflight table column entity describe run := change | continue
      let some old := findTable old table | continue
      let some col := findCol old column | continue
      let rows ← query s!"SELECT id, {quoteIdent column} FROM {quoteIdent table} ORDER BY id"
      let values ← rows.toList.mapM fun row => do
        let id ← liftExcept (row.getAs 0)
        let some value := row.get? 1 | throw (.decode column "preflight did not return the stored value")
        let value ← liftExcept ((value.toColFor col.sqlType).mapError (PgError.decode column))
        return (id, value)
      unless used.contains migration.name do used := used.push migration.name
      let problems := run values
      if problems.isEmpty then checked := checked ++ [s!"{describe} (migration {migration.name}): every stored row passes"]
      else findings := findings ++ [.preflight migration.name s!"{entity}.{column}" problems]
  return (findings, checked, used.toList)

private def plan (snapshot : Schema.Snapshot) (target : Target) (migrations : List SchemaMigration) :
    PgM Status := do
  let diff := LeanDb.Gate.classify target snapshot.specs target.specs migrations
  let mut findings := diff.findings
  for table in target.specs do
    let some old := findTable snapshot.specs table.name | continue
    for col in table.columns do
      let some previous := findCol old col.name | continue
      if let (some prev, some next) := (previous.enumSet, col.enumSet) then
        if next.size < prev.size then
          findings := findings.push (.unsupported s!"{table.name}.{col.name}" "closed EnumSet loses variants")
  unless findings.isEmpty do return .refused findings.toList
  -- A declared fill covers one column, not unrelated changes in that
  -- table. Supply temporary defaults to the classifier for those columns
  -- so it still checks shape compatibility for the rest.
  let fills := diff.fills.toList
  let projected := target.specs.map fun table =>
    { table with columns := table.columns.map fun col =>
        match (fills.lookup table.name).bind (·.lookup col.name) with
        | some value => { col with dflt := some value }
        | none => col }
  let mechanical ← match planMigration snapshot.specs projected with
    | .ok mechanical => pure mechanical
    | .error why => return .refused [.unsupported "schema" why]
  let (preflightFindings, checked, used) ← runPreflights snapshot.specs target diff migrations
  unless preflightFindings.isEmpty do return .refused preflightFindings
  let fillSteps := fills.flatMap fun (table, values) =>
    values.map fun (column, value) => s!"fill {table}.{column} := {value.describe}"
  return .pending {
    storedFingerprint := snapshot.fingerprint, fingerprint := LeanDb.fingerprint target.specs,
    fromVersion := snapshot.version, old := snapshot.specs, migrations := used, fills,
    steps := fillSteps ++ mechanical.steps.map (·.describe), notes := mechanical.notes, checked }

/-- Check the gate without changing the database. The result is a consistent
    read-only snapshot, and apply checks again under the advisory lock. -/
def check (target : Target) (migrations : List SchemaMigration := []) : PgM Status := do
  liftExcept ((Schema.validate target.specs).mapError PgError.config)
  Schema.readOnly fun schema => do
    try
      match ← Schema.readSnapshot schema with
      | none =>
          if let some table ← Schema.firstUnmanagedTable schema then
            return .refused [.unsupported table "the PostgreSQL schema already contains this table and records no LeanDB schema"]
          return .fresh
      | some snapshot =>
          if snapshot.fingerprint == LeanDb.fingerprint target.specs then return .upToDate
          else plan snapshot target migrations
    catch e =>
      match e with
      | .decode "_leandb_meta" why => return .refused [.unreadable why]
      | _ => throw e

/-- Initialize or upgrade to a covered schema in one PostgreSQL transaction.
    Concurrent application starts wait for the first caller's commit. -/
def apply (target : Target) (migrations : List SchemaMigration := []) : PgM Outcome := do
  liftExcept ((Schema.validate target.specs).mapError PgError.config)
  Schema.withLock fun schema => do
    let some snapshot ← Schema.readSnapshot schema | do
      Schema.createFresh schema target.specs
      return .fresh
    if snapshot.fingerprint == LeanDb.fingerprint target.specs then
      Schema.ensureEntityRevisions schema
      return .upToDate
    lockTables snapshot.specs
    match ← plan snapshot target migrations with
    | .pending plan =>
        applyDelta snapshot.specs target.specs plan.fills []
        Schema.ensureEntityRevisions schema
        let report ← journal schema snapshot target.specs (snapshot.version + 1) plan.steps plan.notes plan.migrations
        return .applied plan report
    | refusal => throw (.config refusal.render)

def appliedMigrations : PgM (List String) :=
  Schema.readOnly fun schema => do
    unless ← Schema.relationExists schema "_leandb_applied_migrations" do return []
    let name := Schema.qualified schema "_leandb_applied_migrations"
    let rows ← query s!"SELECT name FROM {name} ORDER BY idx"
    rows.toList.mapM fun row => liftExcept (row.getAs 0)

end Gate

namespace Migration

private def transformsFor (old new : List TableSpec) (steps : List Step) :
    Except PgError Transforms := do
  let mut transforms : Transforms := []
  for step in steps do
    match step with
    | .custom describe _ =>
        throw (.config s!"migration {describe}: a custom step with a SQLite connection cannot run on PostgreSQL")
    | .transform table _ run =>
        unless (findTable old table).isSome && (findTable new table).isSome do
          throw (.config s!"migration transform requires {String.quote table} in both snapshots")
        if (transforms.lookup table).isSome then
          throw (.config s!"multiple migration transforms for {String.quote table}")
        transforms := transforms ++ [(table, run)]
  return transforms

/-- Run one explicit, versioned migration against its exact source stamp.
    PostgreSQL accepts `Step.transformT` and the other backend-neutral
    transforms. Dropping tables or columns requires explicit permission. -/
def apply (migration : LeanDb.Migration) (toVersion : Nat)
    (allowDestructive : Bool := false) : PgM MigrateReport := do
  liftExcept ((Schema.validate migration.snapshot).mapError PgError.config)
  Schema.withLock fun schema => do
    let some snapshot ← Schema.readSnapshot schema
      | throw (.config "cannot run a versioned migration without a source schema")
    unless snapshot.fingerprint == migration.fromFingerprint do
      throw (.config s!"expected source fingerprint {migration.fromFingerprint}, found {snapshot.fingerprint}")
    unless toVersion == snapshot.version + 1 do
      throw (.config s!"expected target version {snapshot.version + 1}, got {toVersion}")
    unless LeanDb.fingerprint migration.snapshot == migration.toFingerprint do
      throw (.config "the target snapshot does not match the declared migration fingerprint")
    let transforms ← liftExcept (transformsFor snapshot.specs migration.snapshot migration.steps)
    let plan ← liftExcept ((planMigration snapshot.specs migration.snapshot (transforms.map (·.1))).mapError PgError.config)
    if plan.destructiveAgainst snapshot.specs && !allowDestructive then
      throw (.config "the migration drops tables or columns; enable allowDestructive to proceed")
    -- A mechanically matching type snapshot can still change the meaning
    -- of stored values. Require a declared transform for those changes.
    let untouched := snapshot.specs.filterMap fun old => do
      if transforms.any (·.1 == old.name) then none else do
        let next ← findTable migration.snapshot old.name
        return if allowDestructive then { old with columns := old.columns.filter fun c => (findCol next c.name).isSome }
          else old
    let diff := LeanDb.Gate.classify { specs := migration.snapshot } untouched migration.snapshot []
    unless diff.findings.isEmpty do throw (.config (LeanDb.Gate.Status.refused diff.findings.toList).render)
    lockTables snapshot.specs
    applyDelta snapshot.specs migration.snapshot [] transforms
    let descriptions := migration.steps.map (·.describe) ++ plan.steps.map (·.describe)
    journal schema snapshot migration.snapshot toVersion descriptions (plan.notes ++ [migration.note]) []

end Migration
end LeanDb.Postgres
