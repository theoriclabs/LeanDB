import LeanDb.Table

/-! # `LeanDb.World` — Pure `Type 0` Typed Relational Store & JSON Snapshots (`Principle 3`)

- `TableStore V : Type 0` stores actual Lean `Row V` values (`Std.TreeMap (Id V) (Row V)` — zero `ColVal` boxing!).
- `World S : Type 0` is computed by recursion on `S : Schema`, keeping `World S` strictly in `Type 0` so `IO.Ref (World S)` works directly.
- Enforces every unique constraint (SQL NULLS DISTINCT), outgoing FK, incoming FK (on delete & natural-key update), and optimistic CAS (`rev`).
- `World.saveJson` / `World.loadJson` provide checksummed portable snapshots that re-verify all `Fact` subtypes & proof invariants on load.
-/

namespace LeanDb

/-- Typed in-memory store for a single table `t : Table V`. -/
structure TableStore (V : Type) where
  nextId : UInt64 := 1
  rows   : Std.TreeMap (Id V) (Row V) := {}

namespace TableStore
def empty : TableStore V := {}
def size (s : TableStore V) : Nat := s.rows.size
def get? (s : TableStore V) (id : Id V) : Option (Row V) := s.rows.get? id
def toArray (s : TableStore V) : Array (Row V) := s.rows.foldl (fun acc _ r => acc.push r) #[]
end TableStore

/-- Pure, `Type 0`, schema-indexed relational world computed by structural recursion on `S`. -/
def World : Schema → Type
  | .nil => PUnit
  | @Schema.cons V _ _ rest => TableStore V × World rest

namespace World

def empty : (S : Schema) → World S
  | .nil => PUnit.unit
  | @Schema.cons _ _ _ rest => (TableStore.empty, empty rest)

instance (S : Schema) : Inhabited (World S) := ⟨empty S⟩

def getStore [Fact V] {t : Table V} : {S : Schema} → HasTable t S → World S → TableStore V
  | _, .here, (s, _) => s
  | _, @HasTable.there _ _ _ _ _ _ _ h', (_, tail) => getStore h' tail

def setStore [Fact V] {t : Table V} : {S : Schema} → HasTable t S → TableStore V → World S → World S
  | _, .here, s, (_, tail) => (s, tail)
  | _, @HasTable.there _ _ _ _ _ _ _ h', s, (s0, tail) => (s0, setStore h' s tail)

def append : {S₁ S₂ : Schema} → World S₁ → World S₂ → World (S₁.append S₂)
  | .nil, _, _, w2 => w2
  | @Schema.cons _ _ _ _, _, (s, tail), w2 => (s, append tail w2)

def split {S₂ : Schema} : (S₁ : Schema) → World (S₁.append S₂) → World S₁ × World S₂
  | .nil, w => (PUnit.unit, w)
  | @Schema.cons _ _ _ rest, (s, tail) =>
    let (w1, w2) := split rest tail
    ((s, w1), w2)

-- ============================================================================
-- Internal Constraint Checkers (Uniques, Outgoing FKs, Incoming FKs)
-- ============================================================================

private def hasTargetRow : (S : Schema) → World S → String → Array String → Array SqlAtom → Bool
  | .nil, _, _, _, _ => false
  | @Schema.cons _ _ t rest, (store, tail), tableName, targetCols, targetAtoms =>
    if t.name == tableName then
      if targetCols.isEmpty then
        match targetAtoms[0]? with
        | some (SqlAtom.int64 raw) => raw.toInt ≥ 0 && store.rows.contains ⟨raw.toInt.toNat.toUInt64⟩
        | _ => false
      else
        store.toArray.any fun r =>
          let pm := t.extractProj r.val
          (List.range targetCols.size).all fun i => pm.get? targetCols[i]! == targetAtoms[i]?
    else hasTargetRow rest tail tableName targetCols targetAtoms

private def checkUniques [Fact V] (t : Table V) (store : TableStore V) (selfId? : Option (Id V)) (v : V) :
    Except DbError Unit := do
  for u in t.uniques do
    let atoms := u.extract v
    if !atoms.any SqlAtom.isNull then
      for r in store.toArray do
        if selfId? != some r.id then
          if u.extract r.val == atoms then
            throw <| DbError.uniqueViolation { table := t.name, constraint := u.name, detail := s!"duplicate key in {t.name}.{u.name}" }

private def checkParent (target : String) (id : Int64) (check : String → Bool) :
    (S : Schema) → World S → Bool
  | .nil, _ => false
  | @Schema.cons _ _ t rest, (store, tail) =>
    if t.name != target then checkParent target id check rest tail
    else t.appendOnly && (store.get? ⟨id.toInt.toNat.toUInt64⟩).any (fun r => check (Fact.toJsonString r.val))

private def checkOutgoingFks [Fact V] {S : Schema} (t : Table V) (wAfter : World S) (v : V) :
    Except DbError Unit := do
  for fk in t.fks do
    for atoms in fk.extractMany v do
      if !atoms.any SqlAtom.isNull then
        if let some check := fk.check? then
          let some (SqlAtom.int64 id) := atoms[0]? | throw (.foreignKeyViolation t.name fk.name fk.targetTable)
          if !checkParent fk.targetTable id (check v) S wAfter then
            throw (.foreignKeyViolation t.name fk.name fk.targetTable "parent predicate failed")
        else if !hasTargetRow S wAfter fk.targetTable fk.targetCols atoms then
          let colDesc := if fk.cols.isEmpty then fk.name else String.intercalate "," (fk.cols.map (·.1)).toList
          throw <| DbError.foreignKeyViolation t.name colDesc fk.targetTable s!"referenced target row not found in {fk.targetTable}"

private def checkIncomingFksGo {S : Schema} (wAfter : World S) (targetTable : String)
    (deletedId? : Option UInt64) (oldProj : Std.TreeMap String SqlAtom) :
    (S' : Schema) → World S' → Except DbError Unit
  | .nil, _ => .ok ()
  | @Schema.cons _ _ u rest, (store, tail) => do
    for fk in u.fks do
      if fk.targetTable == targetTable then
        let colDesc := if fk.cols.isEmpty then fk.name else String.intercalate "," (fk.cols.map (·.1)).toList
        if fk.targetCols.isEmpty then
          if let some delId := deletedId? then
            let delAtom := SqlAtom.int64 (Int64.ofNat delId.toNat)
            for r in store.toArray do
              if (fk.extractMany r.val).any (· == #[delAtom]) then
                throw <| DbError.foreignKeyViolation u.name colDesc targetTable s!"row #{r.id.raw} in {u.name} still references {targetTable}#{delId}"
        else
          let oldAtoms := fk.targetCols.map fun c => oldProj.getD c .null
          if !oldAtoms.any SqlAtom.isNull && !hasTargetRow S wAfter targetTable fk.targetCols oldAtoms then
            for r in store.toArray do
              if (fk.extractMany r.val).any (· == oldAtoms) then
                throw <| DbError.foreignKeyViolation u.name colDesc targetTable s!"row #{r.id.raw} in {u.name} references natural key in {targetTable}"
    checkIncomingFksGo wAfter targetTable deletedId? oldProj rest tail

private def checkIncomingFks {S : Schema} (wAfter : World S) (targetTable : String)
    (deletedId? : Option UInt64) (oldProj : Std.TreeMap String SqlAtom) : Except DbError Unit :=
  checkIncomingFksGo wAfter targetTable deletedId? oldProj S wAfter

-- ============================================================================
-- Typed Point Reads & Atomic Mutations
-- ============================================================================

def get [Fact V] {t : Table V} {S : Schema} [h : HasTableInst t S] (w : World S) (id : Id V) : Option (Row V) :=
  (w.getStore h.witness).get? id

def getBy [Fact V] {t : Table V} {S : Schema} [h : HasTableInst t S] (w : World S)
    (handle : UniqueHandle V K) (key : K) : Option (Row V) :=
  let atoms := handle.spec.toAtoms key
  if atoms.any SqlAtom.isNull then none
  else (w.getStore h.witness).toArray.find? fun r => handle.spec.toAtoms (handle.spec.extract r.val) == atoms

def insert [Fact V] {t : Table V} {S : Schema} [h : HasTableInst t S] (w : World S) (v : V) :
    Except DbError (Row V × World S) := do
  if jsonHasDepthSentinel (Fact.toJson v) then throw (.decodeError t.name .maxDepthExceeded)
  let store := w.getStore h.witness
  checkUniques t store none v
  checkOutgoingFks t w v
  let row : Row V := { id := ⟨store.nextId⟩, rev := 1, val := v }
  let store' : TableStore V := { nextId := store.nextId + 1, rows := store.rows.insert row.id row }
  return (row, w.setStore h.witness store')

def update [Fact V] {t : Table V} {S : Schema} [h : HasTableInst t S] (w : World S)
    (id : Id V) (expectedRev : UInt64) (v : V) : Except DbError (Row V × World S) := do
  if jsonHasDepthSentinel (Fact.toJson v) then throw (.decodeError t.name .maxDepthExceeded)
  let store := w.getStore h.witness
  if t.appendOnly then throw (.readOnly t.name)
  let some oldRow := store.get? id | throw <| DbError.notFound t.name id.raw
  if oldRow.rev != expectedRev then
    throw <| DbError.revisionConflict { table := t.name, id := id.raw, expected := expectedRev, actual := oldRow.rev }
  checkUniques t store (some id) v
  let newRow : Row V := { id, rev := oldRow.rev + 1, val := v }
  let store' : TableStore V := { store with rows := store.rows.insert id newRow }
  let w' := w.setStore h.witness store'
  checkOutgoingFks t w' v
  let oldProj := t.extractProj oldRow.val
  let newProj := t.extractProj v
  if oldProj.toList != newProj.toList then
    checkIncomingFks w' t.name none oldProj
  return (newRow, w')

def upsert [Fact V] {t : Table V} {S : Schema} [h : HasTableInst t S] (w : World S)
    (handle : UniqueHandle V K) (v : V) : Except DbError (Row V × World S) := do
  match w.getBy (t := t) handle (handle.spec.extract v) with
  | some existing => w.update (t := t) existing.id existing.rev v
  | none => w.insert (t := t) v

def delete [Fact V] {t : Table V} {S : Schema} [h : HasTableInst t S] (w : World S) (id : Id V) :
    Except DbError (Bool × World S) := do
  let store := w.getStore h.witness
  if t.appendOnly then throw (.readOnly t.name)
  let some oldRow := store.get? id | return (false, w)
  let store' : TableStore V := { store with rows := store.rows.erase id }
  let w' := w.setStore h.witness store'
  checkIncomingFks w' t.name (some id.raw) (t.extractProj oldRow.val)
  return (true, w')

-- ============================================================================
-- Portable Checksummed JSON Snapshots (`World.saveJson` / `World.loadJson`)
-- ============================================================================

private def encodeTablesJson : (S : Schema) → World S → List (String × Lean.Json)
  | .nil, _ => []
  | @Schema.cons _ _ t rest, (store, tail) =>
    let rowsJson := store.toArray.map fun r =>
      Lean.Json.mkObj [("id", .str (toString r.id.raw)), ("rev", .str (toString r.rev)), ("val", Fact.toJson r.val)]
    (t.name, Lean.Json.mkObj [("nextId", .str (toString store.nextId)), ("rows", .arr rowsJson)]) :: encodeTablesJson rest tail

/-- Export a `World S` to a canonical checksummed JSON snapshot string. -/
def saveJson {S : Schema} (w : World S) : String :=
  let payload := Lean.Json.mkObj [
    ("version", .num 1),
    ("schemaDefs", .arr (S.defs.map TableDef.toJson)),
    ("tables", Lean.Json.mkObj (encodeTablesJson S w))
  ]
  let checksum := (Digest.hashString payload.compress).hex
  (Lean.Json.mkObj [("checksum", .str checksum), ("payload", payload)]).compress

private def decodeTablesJson : (S : Schema) → Std.TreeMap.Raw String Lean.Json → Except DbError (World S)
  | .nil, _ => .ok PUnit.unit
  | @Schema.cons V _ t rest, tmap => do
    let tail ← decodeTablesJson rest tmap
    match tmap.get? t.name with
    | none => throw (.backend "snapshot.corrupt" s!"missing table {t.name}")
    | some tj =>
      let obj ← match tj with | .obj m => .ok m | _ => .error (.backend "snapshot.corrupt" s!"table '{t.name}' not an object")
      let nextIdNat ← match obj.get? "nextId" with
        | some j => (decodeExactNat j).mapError (DbError.decodeError t.name)
        | none => throw (.backend "snapshot.corrupt" "missing nextId")
      let rowsArr ← match obj.get? "rows" with
        | some (.arr rs) => .ok rs
        | _ => .error (.backend "snapshot.corrupt" s!"table '{t.name}' missing rows array")
      if nextIdNat == 0 || nextIdNat > 2^63 then throw (.backend "snapshot.corrupt" "invalid nextId")
      let mut store : TableStore V := { nextId := nextIdNat.toUInt64, rows := {} }
      for rj in rowsArr do
        let robj ← match rj with | .obj m => .ok m | _ => .error (.backend "snapshot.corrupt" "row not an object")
        let idNat ← match robj.get? "id" with | some j => (decodeExactNat j).mapError (DbError.decodeError t.name) | none => .error (.backend "snapshot.corrupt" "missing row id")
        let revNat ← match robj.get? "rev" with | some j => (decodeExactNat j).mapError (DbError.decodeError t.name) | none => .error (.backend "snapshot.corrupt" "missing row rev")
        if idNat == 0 || idNat ≥ nextIdNat || revNat == 0 || revNat ≥ 2^63 || store.rows.contains ⟨idNat.toUInt64⟩ then
          throw (.backend "snapshot.corrupt" "invalid or duplicate id or revision")
        let some vj := robj.get? "val" | throw (.backend "snapshot.corrupt" "missing row val")
        let val ← (Fact.fromJson vj).mapError (DbError.decodeError t.name)
        checkUniques t store none val
        let id : Id V := ⟨idNat.toUInt64⟩
        store := { nextId := max store.nextId (idNat.toUInt64 + 1), rows := store.rows.insert id { id, rev := revNat.toUInt64, val } }
      return (store, tail)

def verifyAllFks {S : Schema} (full : World S) : (S' : Schema) → World S' → Except DbError Unit
  | .nil, _ => .ok ()
  | @Schema.cons _ _ t rest, (store, tail) => do
    for r in store.toArray do checkOutgoingFks t full r.val
    verifyAllFks full rest tail

/-- Load a `World S` from a JSON snapshot, verifying SHA-256 checksum, `Fact` refinements/proofs, uniques, and FKs. -/
def loadJson (S : Schema) (raw : String) : Except DbError (World S) := do
  let root ← (Lean.Json.parse raw).mapError fun e => DbError.backend "snapshot.invalid_json" e
  let .obj rm := root | throw (.backend "snapshot.corrupt" "root not object")
  let some (.str expected) := rm.get? "checksum" | throw (.backend "snapshot.corrupt" "missing checksum")
  let some payload := rm.get? "payload" | throw (.backend "snapshot.corrupt" "missing payload")
  let actual := (Digest.hashString payload.compress).hex
  if actual != expected then
    throw (.backend "snapshot.checksum_mismatch" s!"expected {expected}, got {actual}")
  let .obj pm := payload | throw (.backend "snapshot.corrupt" "payload not object")
  let some (.obj tmap) := pm.get? "tables" | throw (.backend "snapshot.corrupt" "missing tables")
  S.validate
  if pm.get? "version" != some (.num 1) || pm.get? "schemaDefs" != some (.arr (S.defs.map TableDef.toJson)) ||
      tmap.size != S.tableNames.size then
    throw (.backend "snapshot.schema" "expected version 1 with matching schema and tables")
  let w ← decodeTablesJson S tmap
  verifyAllFks w S w
  return w

end World

end LeanDb
