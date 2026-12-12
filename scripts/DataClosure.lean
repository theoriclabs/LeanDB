import Lean
import LeanDb.Data
import LeanOntology

/-! # Ring-0 Closure Guard: Zero FFI / Zero `SQLite` / Zero `TLS` in `LeanDbData` -/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  let forbidden := #[`SQLite, `LeanDb.Sqlite, `LeanDb.Postgres, `LeanDbPgTls, `LeanDb.Database, `LeanDb.Sql]
  for m in mods do
    for bad in forbidden do
      if m == bad || bad.isPrefixOf m then
        throwError s!"DataClosure VIOLATION: LeanDbData transitively imports forbidden module '{m}'!"
  let ownPrefixes := #[`LeanDb, `Ontology]
  for (name, _) in env.constants.map₁.toList do
    if ownPrefixes.any (·.isPrefixOf name) then
      if isExtern env name then
        throwError s!"DataClosure VIOLATION: '@[extern]' declaration '{name}' is forbidden in LeanDbData!"
  logInfo s!"DataClosure OK: {mods.size} modules, 0 FFI / @[extern] in LeanDbData (+ LeanOntology)"
