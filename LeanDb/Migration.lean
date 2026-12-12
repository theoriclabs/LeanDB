import LeanDb.Tx

/-! # `LeanDb.Migration` — Coinductive `SchemaDiff` & Typed Table-CRUD `Migration S₁ S₂`

- `SchemaDiff.check`: $O(|V| + |E|)$ coinductive diff between persisted `TableDef`s and live `Schema`,
  handling self- and mutually-recursive `FactGraph`s via a `visited` set without stack overflow.
  Classifies changes into `additive` (auto-applied) vs `breaking` (refused with `.migrationRequired`).
- `Migration S₁ S₂`: first-class typed schema evolution (`createTable`, `dropTable`, `renameTable`,
  `transformTable`, `id`, `comp`) executable identically on `World S₁ → World S₂`, SQLite, and Postgres.
-/

namespace LeanDb

-- ============================================================================
-- Coinductive `SchemaDiff` ($O(|V| + |E|)$ on Recursive `FactGraph`s)
-- ============================================================================

structure SchemaDiffResult where
  breaking : Array String := #[]
  additive : Array String := #[]
  deriving Repr, BEq

def SchemaDiffResult.isCompatible (r : SchemaDiffResult) : Bool := r.breaking.isEmpty

namespace SchemaDiff

private partial def diffFactType (path : String) (gOld gNew : FactGraph)
    (oldT newT : FactType) (visited : Std.TreeMap String Bool) (acc : SchemaDiffResult) :
    Std.TreeMap String Bool × SchemaDiffResult :=
  match oldT, newT with
  | .ref tid1, .ref tid2 =>
    let key := s!"{tid1.packageName}:{tid1.name}=>{tid2.packageName}:{tid2.name}"
    if visited.contains key then (visited, acc)
    else
      let visited' := visited.insert key true
      match gOld.defs.get? tid1, gNew.defs.get? tid2 with
      | some d1, some d2 => diffFactType path gOld gNew d1 d2 visited' acc
      | _, _ => (visited', { acc with breaking := acc.breaking.push s!"{path}: unresolved recursive ref {key}" })
  | .ref tid1, other =>
    match gOld.defs.get? tid1 with
    | some d1 => diffFactType path gOld gNew d1 other visited acc
    | none => (visited, { acc with breaking := acc.breaking.push s!"{path}: missing old ref {tid1.name}" })
  | other, .ref tid2 =>
    match gNew.defs.get? tid2 with
    | some d2 => diffFactType path gOld gNew other d2 visited acc
    | none => (visited, { acc with breaking := acc.breaking.push s!"{path}: missing new ref {tid2.name}" })
  | .option a, .option b | .list a, .list b | .array a, .array b | .refined a, .refined b | .sigma a, .sigma b =>
    diffFactType path gOld gNew a b visited acc
  | .prod a1 a2, .prod b1 b2 | .sum2 a1 a2, .sum2 b1 b2 | .map a1 a2, .map b1 b2 =>
    let (v1, r1) := diffFactType (path ++ ".1") gOld gNew a1 b1 visited acc
    diffFactType (path ++ ".2") gOld gNew a2 b2 v1 r1
  | .record oldFs, .record newFs =>
    let (v1, r1) := oldFs.foldl (init := (visited, acc)) fun (v, r) of =>
      match newFs.find? (·.name == of.name) with
      | none => (v, { r with breaking := r.breaking.push s!"{path}.{of.name}: field removed" })
      | some nf => diffFactType s!"{path}.{of.name}" gOld gNew of.schema nf.schema v r
    newFs.foldl (init := (v1, r1)) fun (v, r) nf =>
      match oldFs.find? (·.name == nf.name) with
      | some _ => (v, r)
      | none =>
        if nf.hasDefault then (v, { r with additive := r.additive.push s!"{path}.{nf.name}: added with default" })
        else (v, { r with breaking := r.breaking.push s!"{path}.{nf.name}: new required field without default" })
  | .sum oldCs, .sum newCs =>
    let (v1, r1) := oldCs.foldl (init := (visited, acc)) fun (v, r) oc =>
      match newCs.find? (·.tag == oc.tag) with
      | none => (v, { r with breaking := r.breaking.push s!"{path}|{oc.tag}: constructor removed" })
      | some nc =>
        if oc.fields.size != nc.fields.size then
          (v, { r with breaking := r.breaking.push s!"{path}|{oc.tag}: constructor arity changed" })
        else
          (List.range oc.fields.size).foldl (init := (v, r)) fun (vi, ri) i =>
            match oc.fields[i]?, nc.fields[i]? with
            | some of, some nf =>
              if of.name != nf.name then
                (vi, { ri with breaking := ri.breaking.push s!"{path}|{oc.tag}.{of.name}: renamed to {nf.name}" })
              else diffFactType s!"{path}|{oc.tag}.{of.name}" gOld gNew of.schema nf.schema vi ri
            | _, _ => (vi, ri)
    newCs.foldl (init := (v1, r1)) fun (v, r) nc =>
      if oldCs.any (·.tag == nc.tag) then (v, r)
      else (v, { r with additive := r.additive.push s!"{path}|{nc.tag}: constructor added" })
  | a, b =>
    if a == b then (visited, acc)
    else (visited, { acc with breaking := acc.breaking.push s!"{path}: incompatible type change ({repr a} -> {repr b})" })

/-- Compare persisted `oldDefs` against live `newDefs`. Additive changes are auto-applied; breaking changes fail. -/
def check (oldDefs newDefs : Array TableDef) : SchemaDiffResult := Id.run do
  let mut res : SchemaDiffResult := {}
  for od in oldDefs do
    match newDefs.find? (·.name == od.name) with
    | none => res := { res with breaking := res.breaking.push s!"table '{od.name}' dropped (explicit Migration.dropTable required)" }
    | some nd =>
      let (_, r) := diffFactType od.name od.valueType nd.valueType od.valueType.root nd.valueType.root {} res
      res := r
      if od.appendOnly != nd.appendOnly || od.rules != nd.rules || od.fks != nd.fks then
        res := { res with breaking := res.breaking.push s!"{od.name}: changed write policy or foreign keys" }
      for key in od.uniques do
        if !nd.uniques.contains key then
          res := { res with breaking := res.breaking.push s!"{od.name}.{key.1}: changed unique constraint" }
      for (col, oldCt) in od.projCols do
        match nd.projCols.find? (·.1 == col) with
        | some (_, newCt) =>
          if oldCt != newCt then
            res := { res with breaking := res.breaking.push s!"{od.name}.proj_{col}: column type changed ({oldCt.toTag} -> {newCt.toTag})" }
        | none => pure () -- Dropping a projected index column is non-destructive to canonical `_val`
      for (col, _) in nd.projCols do
        if !od.projCols.any (·.1 == col) then
          res := { res with additive := res.additive.push s!"{od.name}.proj_{col}: added projected column" }
      for (uName, _) in nd.uniques do
        if !od.uniques.any (·.1 == uName) then
          res := { res with additive := res.additive.push s!"{od.name}.{uName}: added unique index" }
      for (iName, _) in nd.indexes do
        if !od.indexes.any (·.1 == iName) then
          res := { res with additive := res.additive.push s!"{od.name}.{iName}: added index" }
  for nd in newDefs do
    if !oldDefs.any (·.name == nd.name) then
      res := { res with additive := res.additive.push s!"table '{nd.name}': created" }
  return res

end SchemaDiff

-- ============================================================================
-- Typed Table-CRUD Migrations (`Migration S₁ S₂`)
-- ============================================================================

/-- First-class typed schema migration transforming `World S₁` into `World S₂` (and replayable on SQL). -/
inductive Migration : Schema → Schema → Type 2 where
  | id {S : Schema} : Migration S S
  | comp {S₁ S₂ S₃ : Schema} (m1 : Migration S₁ S₂) (m2 : Migration S₂ S₃) : Migration S₁ S₃
  | keep {U : Type} [Fact U] {S₁ S₂ : Schema} (u : Table U) (m : Migration S₁ S₂) : Migration (.cons u S₁) (.cons u S₂)
  | createTable {V : Type} [Fact V] {S : Schema} (t : Table V) : Migration S (.cons t S)
  | dropTable {V : Type} [Fact V] {S : Schema} (t : Table V) : Migration (.cons t S) S
  | renameTable {V : Type} [Fact V] {S : Schema} (tOld : Table V) (newName : String) :
      Migration (.cons tOld S) (.cons { tOld with name := newName } S)
  | transformTable {V₁ V₂ : Type} [Fact V₁] [Fact V₂] {S : Schema}
      (tOld : Table V₁) (tNew : Table V₂) (f : V₁ → Except DbError V₂) :
      Migration (.cons tOld S) (.cons tNew S)

namespace Migration

/-- Apply a typed `Migration S₁ S₂` purely to `World S₁`, preserving row IDs & revisions and checking uniques + FKs. -/
private def applyWorldRaw : {S₁ S₂ : Schema} → Migration S₁ S₂ → World S₁ → Except DbError (World S₂)
  | _, _, .id, w => .ok w
  | _, _, .comp m1 m2, w => do applyWorldRaw m2 (← applyWorldRaw m1 w)
  | _, _, @Migration.keep _ _ _ _ _ m, (store, tail) => do return (store, ← applyWorldRaw m tail)
  | _, _, @Migration.createTable _ _ _ _, w => .ok (TableStore.empty, w)
  | _, _, @Migration.dropTable _ _ _ _, (_, tail) => .ok tail
  | _, _, @Migration.renameTable _ _ _ _ _, (store, tail) => .ok (store, tail)
  | _, _, @Migration.transformTable _ V₂ _ _ _ _ tNew f, (oldStore, tail) => do
    let mut newRows : Std.TreeMap (Id V₂) (Row V₂) := {}
    let mut tmpStore : TableStore V₂ := { nextId := oldStore.nextId, rows := {} }
    for r in oldStore.toArray do
      let v2 ← f r.val
      if jsonHasDepthSentinel (Fact.toJson v2) then throw (.decodeError tNew.name .maxDepthExceeded)
      for u in tNew.uniques do
        let atoms := u.extract v2
        if !atoms.any SqlAtom.isNull then
          for prev in tmpStore.toArray do
            if u.extract prev.val == atoms then
              throw <| DbError.uniqueViolation { table := tNew.name, constraint := u.name, detail := "duplicate key during transformTable" }
      let id2 : Id V₂ := ⟨r.id.raw⟩
      newRows := newRows.insert id2 { id := id2, rev := r.rev, val := v2 }
      tmpStore := { tmpStore with rows := newRows }
    return (tmpStore, tail)

def applyWorld {S₁ S₂ : Schema} (m : Migration S₁ S₂) (w : World S₁) : Except DbError (World S₂) := do
  let w2 ← applyWorldRaw m w
  World.verifyAllFks w2 S₂ w2
  return w2

end Migration

end LeanDb
