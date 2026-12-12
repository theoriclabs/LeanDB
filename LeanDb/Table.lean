import LeanDb.Fact

/-! # `LeanDb.Table` — Tables & Schemas as First-Class `Type 0` Data (`Principle 2`)

- `Id V` (`UInt64`, unbiased positive `1, 2, ...`) & `Row V` (`id`, `rev`, `val`)
- `SqlColType`, `SqlAtom` (total `Ord` matching SQLite `BINARY` & Postgres `COLLATE "C"`), `SqlScalar`
- `KeySpec V K` & `UniqueHandle V K` for single & composite natural keys
- `Table V` plain value builders (`.unique`, `.index`, `.fk`, `.fkOpt`, `.fkSelf`, `.fkNatural`)
- `TableDef` erased schema metadata (JSON-serializable for `_leandb_meta` & `SchemaDiff`)
- `Schema : Type 1` (`Schema.of [t1, t2, ...]`), `HasTable t S`, `TableMask`, `DbError`.
-/

namespace LeanDb

-- ============================================================================
-- Errors & Table Masks
-- ============================================================================

structure UniqueConflict where
  table      : String
  constraint : String
  detail     : String := ""
  deriving Repr, BEq, DecidableEq

structure RevisionConflict where
  table    : String
  id       : UInt64
  expected : UInt64
  actual   : UInt64
  deriving Repr, BEq, DecidableEq

inductive DbError where
  | uniqueViolation (c : UniqueConflict)
  | revisionConflict (c : RevisionConflict)
  | foreignKeyViolation (table column targetTable : String) (detail : String := "")
  | notFound (table : String) (id : UInt64)
  | decodeError (table : String) (err : DecodeError)
  | migrationRequired (issues : Array String)
  | readOnly (op : String)
  | closed
  | backend (code message : String)
  | userError (message : String)
  deriving Repr, BEq

def DbError.message : DbError → String
  | .uniqueViolation c => s!"unique violation on {c.table}.{c.constraint}: {c.detail}"
  | .revisionConflict c => s!"revision conflict on {c.table}#{c.id}: expected {c.expected}, actual {c.actual}"
  | .foreignKeyViolation t col tgt d => s!"foreign key violation on {t}.{col} -> {tgt}: {d}"
  | .notFound t id => s!"row not found: {t}#{id}"
  | .decodeError t e => s!"decode error in {t}: {e.message}"
  | .migrationRequired is => s!"migration required: {String.intercalate "; " is.toList}"
  | .readOnly op => s!"read-only database cannot execute {op}"
  | .closed => "database is closed"
  | .backend c m => s!"backend error [{c}]: {m}"
  | .userError m => m

instance : ToString DbError := ⟨DbError.message⟩

/-- Static table-touch mask for query invalidation and PubSub fan-out. -/
structure TableMask where
  isAll : Bool := false
  names : Array String := #[]
  deriving Repr, BEq, Inhabited

namespace TableMask
def empty : TableMask := { isAll := false, names := #[] }
def all : TableMask := { isAll := true, names := #[] }
def singleton (name : String) : TableMask := { isAll := false, names := #[name] }
def ofList (ns : List String) : TableMask :=
  let dedup := ns.foldl (fun acc n => if acc.contains n then acc else acc.push n) #[]
  { isAll := false, names := dedup }
def union (a b : TableMask) : TableMask :=
  if a.isAll || b.isAll then all
  else { isAll := false, names := b.names.foldl (fun acc n => if acc.contains n then acc else acc.push n) a.names }
def contains (m : TableMask) (name : String) : Bool := m.isAll || m.names.contains name
def intersects (a b : TableMask) : Bool :=
  if a.isAll && (b.isAll || !b.names.isEmpty) then true
  else if b.isAll && !a.names.isEmpty then true
  else a.names.any (b.names.contains ·)
def isEmpty (m : TableMask) : Bool := !m.isAll && m.names.isEmpty
end TableMask

-- ============================================================================
-- Typed Row Identity & Rows (`Id V`, `Row V`)
-- ============================================================================

/-- Phantom-typed row identity. Unbiased positive 64-bit integer (`1, 2, ...`). -/
structure Id (V : Type) where
  raw : UInt64
  deriving Inhabited

/-- Unambiguous alias for `LeanDb.Id` (avoids Prelude `_root_.Id` collision under `open LeanDb`). -/
abbrev RowId := LeanDb.Id

/-- Untyped positive row ID for self-referential FKs (`parentId : Option RawId`), avoiding CIC positivity cycles. -/
structure RawId where
  raw : UInt64
  deriving BEq, DecidableEq, Ord, Hashable, Repr, Inhabited

instance : ToString RawId := ⟨fun i => s!"#{i.raw}"⟩

instance : Fact RawId where
  typeId := { packageName := "leandb.prim", name := "RawId" }
  factType := .uint64
  encodeJson _ id := .str (toString id.raw)
  decodeJson _ j := do
    let n ← decodeExactNat j
    if n > 18446744073709551615 then throw { code := "fact.out_of_range", detail := "RawId overflow" }
    return ⟨n.toUInt64⟩
  digest _ id := Digest.hashString s!"rawid:{id.raw}"

def Id.toRawId (i : Id V) : RawId := ⟨i.raw⟩
def RawId.toId (r : RawId) : Id V := ⟨r.raw⟩
instance : Repr (Id V) := ⟨fun i _ => f!"Id.mk {i.raw}"⟩
instance : BEq (Id V) := ⟨fun a b => a.raw == b.raw⟩
instance : DecidableEq (Id V) := fun a b =>
  if h : a.raw = b.raw then isTrue (by cases a; cases b; cases h; rfl) else isFalse (fun heq => h (by cases heq; rfl))
instance : Ord (Id V) := ⟨fun a b => compare a.raw b.raw⟩
instance : Hashable (Id V) := ⟨fun a => hash a.raw⟩
instance : LT (Id V) := ⟨fun a b => a.raw < b.raw⟩
instance (a b : Id V) : Decidable (a < b) := inferInstanceAs (Decidable (a.raw < b.raw))
instance : LE (Id V) := ⟨fun a b => a.raw ≤ b.raw⟩
instance (a b : Id V) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.raw ≤ b.raw))
instance : ToString (Id V) := ⟨fun i => s!"#{i.raw}"⟩

instance [Fact V] : Fact (Id V) where
  typeId := { packageName := "leandb.prim", name := s!"Id({(Fact.typeId (α := V)).name})" }
  factType := .uint64
  encodeJson _ id := .str (toString id.raw)
  decodeJson _ j := do
    let n ← decodeExactNat j
    if n > 18446744073709551615 then throw { code := "fact.out_of_range", detail := "Id overflow" }
    return ⟨n.toUInt64⟩
  digest _ id := Digest.hashString s!"id:{(Fact.typeId (α := V)).name}:{id.raw}"

/-- Every persisted row carries its typed `id`, monotonic `rev` (CAS), and strong fact `val`. -/
structure Row (V : Type) where
  id  : Id V
  rev : UInt64
  val : V
  deriving BEq, Repr

instance [Inhabited V] : Inhabited (Row V) := ⟨{ id := ⟨0⟩, rev := 0, val := default }⟩

-- ============================================================================
-- SQL-Indexable Scalar Projections (`SqlColType`, `SqlAtom`, `SqlScalar`)
-- ============================================================================

inductive SqlColType where
  | int64 | text | blob
  deriving Repr, BEq, DecidableEq, Inhabited

def SqlColType.toTag : SqlColType → String | .int64 => "int64" | .text => "text" | .blob => "blob"
def SqlColType.ofTag : String → Except String SqlColType
  | "int64" => .ok .int64 | "text" => .ok .text | "blob" => .ok .blob
  | s => .error s!"unknown SqlColType: {s}"

/-- Projected column value stored in SQL B-tree columns `proj_<col>`. Total `Ord` matches SQLite/Postgres `"C"`. -/
inductive SqlAtom where | null | int64 (v : Int64) | text (v : String) | blob (v : ByteArray)
  deriving Repr, Inhabited

private def byteArrayCmp (a b : ByteArray) : Ordering :=
  let n := min a.size b.size
  let rec go (i : Nat) : Ordering :=
    if i < n then match compare (a.get! i) (b.get! i) with | .eq => go (i + 1) | o => o
    else compare a.size b.size
  go 0

instance : BEq SqlAtom := ⟨fun a b => match a, b with
  | .null, .null => true | .int64 x, .int64 y => x == y
  | .text x, .text y => x == y | .blob x, .blob y => x.data == y.data | _, _ => false⟩

instance : Ord SqlAtom := ⟨fun a b => match a, b with
  | .null, .null => .eq | .null, _ => .lt | _, .null => .gt
  | .int64 x, .int64 y => compare x y | .int64 _, _ => .lt | _, .int64 _ => .gt
  | .text x, .text y => byteArrayCmp x.toUTF8 y.toUTF8 | .text _, .blob _ => .lt | .blob _, .text _ => .gt
  | .blob x, .blob y => byteArrayCmp x y⟩

def SqlAtom.isNull : SqlAtom → Bool | .null => true | _ => false

/-- Typeclass for Lean values that can be projected into indexed SQL columns. -/
class SqlScalar (α : Type) where
  colType : SqlColType
  toSql   : α → SqlAtom

@[instance_reducible] private def mkSqlInt (f : α → Int64) : SqlScalar α := ⟨.int64, fun a => .int64 (f a)⟩
@[instance_reducible] private def mkSqlTxt (f : α → String) : SqlScalar α := ⟨.text, fun a => .text (f a)⟩

instance : SqlScalar String := mkSqlTxt id
instance : SqlScalar Bool := mkSqlInt fun b => if b then 1 else 0
instance : SqlScalar Int64 := mkSqlInt id
instance : SqlScalar Int32 := mkSqlInt fun v => Int64.ofInt v.toInt
instance : SqlScalar Int16 := mkSqlInt fun v => Int64.ofInt v.toInt
instance : SqlScalar Int8 := mkSqlInt fun v => Int64.ofInt v.toInt
instance : SqlScalar UInt64 := mkSqlInt uint64ToSqlInt64
instance : SqlScalar UInt32 := mkSqlInt fun v => Int64.ofNat v.toNat
instance : SqlScalar UInt16 := mkSqlInt fun v => Int64.ofNat v.toNat
instance : SqlScalar UInt8 := mkSqlInt fun v => Int64.ofNat v.toNat
private def padNat6 (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (6 - min 6 s.length) '0') ++ s

/-- Order-preserving canonical decimal key for arbitrary-precision `Nat` (`COLLATE "C"` / `BINARY`). -/
def natOrderKey (n : Nat) : String :=
  let s := toString n; padNat6 s.length ++ ":" ++ s

/-- Order-preserving canonical decimal key for arbitrary-precision `Int` (`COLLATE "C"` / `BINARY`). -/
def intOrderKey : Int → String
  | Int.ofNat n => "p" ++ natOrderKey n
  | Int.negSucc k =>
    let s := toString (k + 1)
    let invLen := padNat6 (999999 - min 999999 s.length)
    let invDigs := String.ofList (s.toList.map fun c => Char.ofNat (48 + (57 - c.toNat)))
    "n" ++ invLen ++ ":" ++ invDigs

instance : SqlScalar Nat := mkSqlTxt natOrderKey
instance : SqlScalar Int := mkSqlTxt intOrderKey
instance : SqlScalar Timestamp := mkSqlInt (·.epochMillis)
instance : SqlScalar Float64Bits := mkSqlInt fun f => uint64ToSqlInt64 f.totalOrderKey
instance : SqlScalar Digest := mkSqlTxt (·.hex)
instance : SqlScalar ByteArray := ⟨.blob, .blob⟩
instance : SqlScalar (Id V) := mkSqlInt fun i => Int64.ofNat i.raw.toNat
instance : SqlScalar RawId := mkSqlInt fun i => Int64.ofNat i.raw.toNat
instance (n : Nat) : SqlScalar (Fin n) := mkSqlInt fun x => Int64.ofNat x.val
instance [SqlScalar α] (P : α → Prop) [∀ x, Decidable (P x)] : SqlScalar { x : α // P x } :=
  ⟨SqlScalar.colType (α := α), fun x => SqlScalar.toSql x.val⟩
instance [SqlScalar α] : SqlScalar (Option α) :=
  ⟨SqlScalar.colType (α := α), fun | none => .null | some a => SqlScalar.toSql a⟩
instance : SqlScalar Ontology.Name := mkSqlTxt (·.value)
instance : SqlScalar Ontology.Title := mkSqlTxt (·.value)
instance : SqlScalar Ontology.Text := mkSqlTxt (·.value)
instance : SqlScalar Ontology.Email := mkSqlTxt (·.value)
instance : SqlScalar Ontology.Instant := mkSqlInt fun v => Int64.ofInt v.value

-- ============================================================================
-- Composite Key Projections & Unique Handles
-- ============================================================================

/-- Compile-time witness recording whether `f : V → K` is the literal direct field projection `(·.<name>)`. -/
structure DirectProj (name : String) {V K : Type} (f : V → K) where isDirect : Bool

open Lean Elab Tactic Meta in
elab "leandb_detect_direct" : tactic => do
  let args := (← whnf (← getMainTarget)).getAppArgs
  let isExactProj (vTy : Expr) (cName : Name) (col : String) : MetaM Bool := do
    let .const s _ := (← whnf vTy).getAppFn | return false
    return Lean.isStructure (← getEnv) s && cName == s ++ Name.mkSimple col &&
      (Lean.getStructureFields (← getEnv) s).any (·.getString! == col)
  let isDir : Bool ← if args.size < 4 then pure false else match ← whnf args[0]! with
    | .lit (.strVal col) =>
      let fE := args[3]!.consumeMData
      if let .const cName _ := fE.getAppFn then isExactProj args[1]! cName col
      else lambdaTelescope fE fun xs body => do
        if xs.size != 1 then return false
        let x := xs[0]!.fvarId!; let b := body.consumeMData
        if let .proj s idx inner := b then
          if inner.consumeMData == .fvar x then
            return (Lean.getStructureFields (← getEnv) s)[idx]?.map (·.getString!) == some col
        if b.isApp then
          if let .const cName _ := b.getAppFn then
            if b.getAppArgs.back? == some (.fvar x) then return ← isExactProj args[1]! cName col
        return false
    | _ => pure false
  closeMainGoal `leandb_detect_direct (mkApp5 (mkConst ``DirectProj.mk) args[0]! args[1]! args[2]! args[3]! (mkConst (if isDir then ``Bool.true else ``Bool.false)))

private def dirCol {V K : Type} {f : V → K} (n : String) (d : DirectProj n f) : Array String :=
  if d.isDirect then #[n] else #[]

/-- Projected key specification (1, 2, or 3 SQL-indexable columns). -/
structure KeySpec (V K : Type) where
  cols       : Array (String × SqlColType)
  directCols : Array String := #[]
  extract    : V → K
  toAtoms    : K → Array SqlAtom

namespace KeySpec
def col (n : String) (f : V → K) [SqlScalar K] (d : DirectProj n f := by leandb_detect_direct) : KeySpec V K :=
  { cols := #[(n, SqlScalar.colType (α := K))], directCols := dirCol n d, extract := f, toAtoms := fun k => #[SqlScalar.toSql k] }

/-- Combine scalar or product keys in index order. -/
def pair (a : KeySpec V A) (b : KeySpec V B) : KeySpec V (A × B) :=
  { cols := a.cols ++ b.cols, directCols := a.directCols ++ b.directCols
    extract := fun v => (a.extract v, b.extract v)
    toAtoms := fun k => a.toAtoms k.1 ++ b.toAtoms k.2 }

def cols2 (n1 : String) (f1 : V → A) (n2 : String) (f2 : V → B) [SqlScalar A] [SqlScalar B]
    (d1 : DirectProj n1 f1 := by leandb_detect_direct) (d2 : DirectProj n2 f2 := by leandb_detect_direct) : KeySpec V (A × B) :=
  pair (col n1 f1 d1) (col n2 f2 d2)

def cols3 (n1 : String) (f1 : V → A) (n2 : String) (f2 : V → B) (n3 : String) (f3 : V → C) [SqlScalar A] [SqlScalar B] [SqlScalar C]
    (d1 : DirectProj n1 f1 := by leandb_detect_direct) (d2 : DirectProj n2 f2 := by leandb_detect_direct)
    (d3 : DirectProj n3 f3 := by leandb_detect_direct) : KeySpec V (A × B × C) :=
  pair (col n1 f1 d1) (cols2 n2 f2 n3 f3 d2 d3)
end KeySpec

/-- Typed handle to a declared unique index on table `t`, enabling `Query.getBy` and `Tx.upsert`. -/
structure UniqueHandle (V K : Type) where
  tableName : String
  name      : String
  spec      : KeySpec V K

structure UniqueDef (V : Type) where
  name       : String
  cols       : Array (String × SqlColType)
  directCols : Array String := #[]
  extract    : V → Array SqlAtom

abbrev IndexDef := UniqueDef

structure ForeignKey (V : Type) where
  name        : String
  cols        : Array (String × SqlColType)
  directCols  : Array String := #[]
  targetTable : String
  targetCols  : Array String := #[]
  extractMany : V → Array (Array SqlAtom)
  check?      : Option (V → String → Bool) := none
  isSelf      : Bool := false
  isMany      : Bool := false

/-- A table is plain `Type 0` Lean data carrying its name, strong `Fact V`, and declared indexes/constraints. -/
structure Table (V : Type) [Fact V] where
  name    : String
  appendOnly : Bool := false
  uniques : Array (UniqueDef V) := #[]
  indexes : Array (IndexDef V) := #[]
  fks     : Array (ForeignKey V) := #[]

namespace Table

def create (V : Type) [Fact V] (name : String) : Table V := { name }

/-- Inserts only. Explicit migrations can still transform the table. -/
def immutable [Fact V] (t : Table V) : Table V := { t with appendOnly := true }

def unique [Fact V] (t : Table V) (name : String) (spec : KeySpec V K) : Table V :=
  { t with uniques := t.uniques.push { name, cols := spec.cols, directCols := spec.directCols, extract := fun v => spec.toAtoms (spec.extract v) } }

def uniqueCol [Fact V] [SqlScalar K] (t : Table V) (colName : String) (f : V → K)
    (dp : DirectProj colName f := by leandb_detect_direct) : Table V :=
  t.unique s!"uq_{colName}" (KeySpec.col colName f dp)

def uniqueWithHandle [Fact V] (t : Table V) (name : String) (spec : KeySpec V K) : Table V × UniqueHandle V K :=
  (t.unique name spec, { tableName := t.name, name, spec })

def handleOf [Fact V] (t : Table V) (name : String) (spec : KeySpec V K) : UniqueHandle V K :=
  { tableName := t.name, name, spec }

def digestKey [Fact V] : KeySpec V Digest :=
  KeySpec.col "_content_hash" Fact.digestOf

/-- Deduplicate by structural digest. The stored fact is checked on every intern hit. -/
def contentAddressed [Fact V] (t : Table V) : Table V :=
  t.immutable.unique "uq_content_hash" digestKey

def index [Fact V] (t : Table V) (name : String) (spec : KeySpec V K) : Table V :=
  { t with indexes := t.indexes.push { name, cols := spec.cols, directCols := spec.directCols, extract := fun v => spec.toAtoms (spec.extract v) } }

def indexCol [Fact V] [SqlScalar K] (t : Table V) (colName : String) (f : V → K)
    (dp : DirectProj colName f := by leandb_detect_direct) : Table V :=
  t.index s!"idx_{colName}" (KeySpec.col colName f dp)

private def addFk [Fact V] (t : Table V) (name : String) (cols : Array (String × SqlColType))
    (directCols : Array String) (targetTable : String) (targetCols : Array String)
    (extractMany : V → Array (Array SqlAtom)) (isSelf := false) (isMany := false) : Table V :=
  { t with fks := t.fks.push { name, cols, directCols, targetTable, targetCols, extractMany, isSelf, isMany } }

def fk [Fact V] [Fact W] (t : Table V) (c : String) (f : V → Id W) (tgt : Table W) (d : DirectProj c f := by leandb_detect_direct) : Table V :=
  addFk t s!"fk_{c}_{tgt.name}" #[(c, .int64)] (dirCol c d) tgt.name #[] (fun v => #[#[SqlScalar.toSql (f v)]])

/-- A validated reference to an immutable parent. Version the rule name when its meaning changes. -/
def fkWhere [Fact V] [Fact W] (t : Table V) (rule c : String) (f : V → Id W)
    (target : Table W) (accept : V → W → Bool) (d : DirectProj c f := by leandb_detect_direct) : Table V :=
  let check (child : V) (raw : String) : Bool :=
    match Fact.fromJsonString (α := W) raw with
    | .ok parent => accept child parent
    | .error _ => false
  { t with fks := t.fks.push {
    name := rule, cols := #[(c, .int64)], directCols := dirCol c d, targetTable := target.name
    extractMany := fun v => #[#[SqlScalar.toSql (f v)]], check? := some check } }

def fkOpt [Fact V] [Fact W] (t : Table V) (c : String) (f : V → Option (Id W)) (tgt : Table W) (d : DirectProj c f := by leandb_detect_direct) : Table V :=
  addFk t s!"fk_{c}_{tgt.name}" #[(c, .int64)] (dirCol c d) tgt.name #[] (fun v => #[#[SqlScalar.toSql (f v)]])

def fkSelf [Fact V] (t : Table V) (c : String) (f : V → Option RawId) (d : DirectProj c f := by leandb_detect_direct) : Table V :=
  addFk t s!"fk_{c}_self" #[(c, .int64)] (dirCol c d) t.name #[] (fun v => #[#[SqlScalar.toSql (f v)]]) true

def fkNatural [Fact V] [Fact W] [SqlScalar K] (t : Table V) (c : String) (f : V → K) (tgt : Table W) (tc : String) (d : DirectProj c f := by leandb_detect_direct) : Table V :=
  addFk t s!"fk_{c}_{tgt.name}_{tc}" #[(c, SqlScalar.colType (α := K))] (dirCol c d) tgt.name #[tc] (fun v => #[#[SqlScalar.toSql (f v)]])

def fkMany [Fact V] [Fact W] (t : Table V) (name : String) (f : V → Array (Id W)) (tgt : Table W) : Table V :=
  addFk t s!"fk_{name}_{tgt.name}" #[] #[] tgt.name #[] (fun v => (f v).map fun id => #[SqlScalar.toSql id]) false true

def fkSelfMany [Fact V] (t : Table V) (name : String) (f : V → Array RawId) : Table V :=
  addFk t s!"fk_{name}_self" #[] #[] t.name #[] (fun v => (f v).map fun id => #[SqlScalar.toSql id]) true true

/-- Deduplicated SQL projection columns (`proj_<col>`) materialized on disk for this table. -/
def projColumns [Fact V] (t : Table V) : Array (String × SqlColType) := Id.run do
  let mut out : Array (String × SqlColType) := #[]
  let mut seen : Array String := #[]
  let add (cs : Array (String × SqlColType)) (o : Array (String × SqlColType)) (s : Array String) :=
    cs.foldl (fun (o, s) (n, ct) => if s.contains n then (o, s) else (o.push (n, ct), s.push n)) (o, s)
  for u in t.uniques do let (o, s) := add u.cols out seen; out := o; seen := s
  for i in t.indexes do let (o, s) := add i.cols out seen; out := o; seen := s
  for f in t.fks     do let (o, s) := add f.cols out seen; out := o; seen := s
  return out

/-- Is `col` a direct literal field projection (`(·.<col>)`) on `t`? Only direct projections may be pushed down by `where%`/`on%`! -/
def hasDirectProj [Fact V] (t : Table V) (col : String) : Bool :=
  t.uniques.toList.any (fun u => u.directCols.toList.any (· == col)) ||
  t.indexes.toList.any (fun i => i.directCols.toList.any (· == col)) ||
  t.fks.toList.any (fun f => !f.isMany && f.directCols.toList.any (· == col))

/-- Extract every projected column value (`colName → SqlAtom`) for a fact `v`. -/
def extractProj [Fact V] (t : Table V) (v : V) : Std.TreeMap String SqlAtom := Id.run do
  let mut m : Std.TreeMap String SqlAtom := {}
  for u in t.uniques do
    let atoms := u.extract v
    for i in [:u.cols.size] do
      if let (some (n, _), some a) := (u.cols[i]?, atoms[i]?) then m := m.insert n a
  for idx in t.indexes do
    let atoms := idx.extract v
    for i in [:idx.cols.size] do
      if let (some (n, _), some a) := (idx.cols[i]?, atoms[i]?) then m := m.insert n a
  for f in t.fks do
    if !f.isMany then
      if let some atoms := (f.extractMany v)[0]? then
        for i in [:f.cols.size] do
          if let (some (n, _), some a) := (f.cols[i]?, atoms[i]?) then m := m.insert n a
  return m

private def listIsPrefix : List String → List String → Bool
  | [], _ => true
  | x :: xs, y :: ys => x == y && listIsPrefix xs ys
  | _ :: _, [] => false

/-- Does `cols` form a valid left-to-right direct-field prefix of `_id` or any declared unique/index/FK on `t`? -/
def hasIndexPrefix [Fact V] (t : Table V) (cols : Array String) : Bool :=
  let cs := cols.toList
  if cs.isEmpty then false
  else if cs == ["_id"] then true
  else
    cs.all (t.hasDirectProj ·) && (
      t.uniques.toList.any (fun u => listIsPrefix cs (u.cols.toList.map (·.1))) ||
      t.indexes.toList.any (fun i => listIsPrefix cs (i.cols.toList.map (·.1))) ||
      t.fks.toList.any (fun f => !f.isMany && listIsPrefix cs (f.cols.toList.map (·.1))))

end Table

/-- Erased, JSON-serializable metadata for a single table (persisted in `_leandb_meta`). -/
structure TableDef where
  name      : String
  valueType : FactGraph
  appendOnly : Bool := false
  rules : Array String := #[]
  projCols  : Array (String × SqlColType) := #[]
  uniques   : Array (String × Array String) := #[]
  indexes   : Array (String × Array String) := #[]
  fks       : Array (String × Array String × String × Array String) := #[]

def Table.toDef [Fact V] (t : Table V) : TableDef where
  appendOnly := t.appendOnly
  rules := (t.fks.filter (·.check?.isSome)).map (·.name)
  name := t.name; valueType := Fact.graph V; projCols := t.projColumns
  uniques := t.uniques.map fun u => (u.name, u.cols.map (·.1))
  indexes := t.indexes.map fun i => (i.name, i.cols.map (·.1))
  fks := t.fks.map fun f => (f.name, f.cols.map (·.1), f.targetTable, f.targetCols)

namespace TableDef
private def namedColsToJson (xs : Array (String × Array String)) : Lean.Json :=
  .arr (xs.map fun (n, cs) => .mkObj [("name", .str n), ("cols", .arr (cs.map .str))])
private def namedColsFromJson (j : Lean.Json) (k : String) : Except String (Array (String × Array String)) := do
  (← j.getObjValAs? (Array Lean.Json) k).mapM fun u => return (← u.getObjValAs? String "name", ← u.getObjValAs? (Array String) "cols")

def toJson (d : TableDef) : Lean.Json :=
  .mkObj [("name", .str d.name), ("valueType", d.valueType.toJson),
    ("appendOnly", .bool d.appendOnly), ("rules", .arr (d.rules.map .str)),
    ("projCols", .arr (d.projCols.map fun (n, ct) => .arr #[.str n, .str ct.toTag])),
    ("uniques", namedColsToJson d.uniques), ("indexes", namedColsToJson d.indexes),
    ("fks", .arr (d.fks.map fun (n, cs, tgt, tcs) => .mkObj [("name", .str n), ("cols", .arr (cs.map .str)), ("target", .str tgt), ("targetCols", .arr (tcs.map .str))]))]

def fromJson (j : Lean.Json) : Except String TableDef := do
  let projCols ← (← j.getObjValAs? (Array Lean.Json) "projCols").mapM fun p => do
    let ps ← p.getArr?; if h : ps.size = 2 then return (← ps[0].getStr?, ← SqlColType.ofTag (← ps[1].getStr?)) else throw "invalid projCol"
  let fks ← (← j.getObjValAs? (Array Lean.Json) "fks").mapM fun f =>
    return (← f.getObjValAs? String "name", ← f.getObjValAs? (Array String) "cols", ← f.getObjValAs? String "target", ← f.getObjValAs? (Array String) "targetCols")
  return { name := ← j.getObjValAs? String "name", valueType := ← FactGraph.fromJson (← j.getObjVal? "valueType"),
           appendOnly := ← j.getObjValAs? Bool "appendOnly", rules := ← j.getObjValAs? (Array String) "rules",
           projCols, uniques := ← namedColsFromJson j "uniques", indexes := ← namedColsFromJson j "indexes", fks }
end TableDef

/-- Heterogeneous list of typed tables (`Schema : Type 1`, while `World S : Type 0`). -/
inductive Schema : Type 1 where | nil : Schema | cons {V : Type} [Fact V] (t : Table V) (rest : Schema) : Schema

syntax "Schema.of " "[" term,* "]" : term
macro_rules
  | `(Schema.of []) => `(Schema.nil)
  | `(Schema.of [$t]) => `(Schema.cons $t Schema.nil)
  | `(Schema.of [$t, $ts,*]) => `(Schema.cons $t (Schema.of [$ts,*]))

namespace Schema
def append : Schema → Schema → Schema | .nil, s2 => s2 | @Schema.cons _ _ t r, s2 => .cons t (append r s2)
def defs : Schema → Array TableDef | .nil => #[] | @Schema.cons _ _ t r => #[t.toDef] ++ defs r
def tableNames : Schema → Array String | .nil => #[] | @Schema.cons _ _ t r => #[t.name] ++ tableNames r
def validate (s : Schema) : Except DbError Unit := do
  let defs := s.defs
  let mut seen := #[]
  for td in defs do
    let name := td.name.toLower
    if name.isEmpty || seen.contains name || name.startsWith "_leandb_" || name.startsWith "__leandb_" then
      throw (.userError s!"invalid or duplicate table name {td.name}")
    seen := seen.push name
    for (rule, _, target, cols) in td.fks do
      let some parent := defs.find? (·.name == target)
        | throw (.userError s!"{td.name}.{rule} has no target {target}")
      if td.rules.contains rule && !parent.appendOnly then
        throw (.userError s!"{td.name}.{rule} requires an immutable target")
      if !cols.isEmpty && !parent.uniques.any (·.2 == cols) then
        throw (.userError s!"{td.name}.{rule} requires a unique target key")
end Schema

/-- Compile-time proof that `t` is a member of schema `S`. -/
inductive HasTable {V : Type} [Fact V] (t : Table V) : Schema → Type 1 where
  | here {rest : Schema} : HasTable t (.cons t rest)
  | there {W : Type} [Fact W] {u : Table W} {rest : Schema} : HasTable t rest → HasTable t (.cons u rest)

class HasTableInst {V : Type} [Fact V] (t : Table V) (S : Schema) : Type 1 where witness : HasTable t S

instance (priority := 1100) [Fact V] {t : Table V} {rest : Schema} : HasTableInst t (.cons t rest) := ⟨.here⟩
instance (priority := 1000) [Fact V] [Fact W] {t : Table V} {u : Table W} {rest : Schema} [h : HasTableInst t rest] :
    HasTableInst t (.cons u rest) := ⟨.there h.witness⟩

end LeanDb
