import Lean
import LeanDb.Data
import LeanOntology

/-! # Ring-0 Axiom & `sorry` Audit (`0 sorry`, `0 custom axioms`) -/

open Lean Elab Command

private def allowedAxioms : NameSet :=
  ({} : NameSet)
    |>.insert ``propext
    |>.insert ``Classical.choice
    |>.insert ``Quot.sound

private def assertAxioms (n : Name) : CommandElabM Unit := do
  let env ← getEnv
  unless env.contains n do
    throwError "CheckAxioms: unknown theorem '{n}'"
  let axs ← collectAxioms n
  let extra := axs.toList.filter (fun a => !allowedAxioms.contains a)
  unless extra.isEmpty do
    throwError "CheckAxioms VIOLATION: '{n}' depends on disallowed axioms {extra}"

#eval show CommandElabM Unit from do
  let laws : Array Name := #[
    ``LeanDb.Laws.uint64_sql_roundtrip,
    ``LeanDb.Laws.sql_uint64_roundtrip,
    ``LeanDb.Laws.fact_subtype_sound,
    ``LeanDb.Laws.fact_fin_sound,
    ``LeanDb.Laws.world_tx_query_pure,
    ``LeanDb.Laws.tableMask_union_contains,
    ``LeanDb.Laws.sqlExpr_conservativeWith_sound,
    ``LeanDb.Laws.sqlExpr_conservative_sound
  ]
  for thm in laws do
    assertAxioms thm

  let env ← getEnv
  let ownPrefixes := #[`LeanDb, `Ontology]
  let mut checked := 0
  for (name, _) in env.constants.map₁.toList do
    if ownPrefixes.any (·.isPrefixOf name) then
      let axs ← collectAxioms name
      if axs.contains ``sorryAx then
        throwError "CheckAxioms VIOLATION: '{name}' depends on sorryAx!"
      checked := checked + 1
  logInfo s!"CheckAxioms OK: {laws.size} formal laws verified, {checked} declarations scanned, 0 sorry, 0 custom axioms"
