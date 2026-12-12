import Lean
import LeanDb.Scalars

/-! # `LeanDb.Fact` — Strong Algebraic Facts (`Principle 1`)

Every storable fact `V` implements `Fact V`:
- Lossless canonical JSON encode/decode (`UInt64`/`Int64` decimal strings, `Float64Bits` hex, `ByteArray` base64url)
- Deterministic structural SHA-256 hashing (`Fact.digestOf : V → Digest`)
- Recursive `FactType` / `FactGraph` descriptor for schema diffing & migrations
- First-class support for:
  - Decidable refinement subtypes (`{ x : α // P x }`, `Fin n`, `PosNat`)
  - 0-byte erased decidable proof fields (`wf : P f₁ .. fₖ`) re-verified on decode
  - Dependent pairs (`(k : κ) × β k`)
  - `Epistemic α` provenance
  - Single & mutually recursive inductives (`deriving Fact`)
- Compile-time rejection of function closures, `IO`, mutable refs, non-decidable `Prop`, and `Password`/`PasswordHash`.
-/

namespace LeanDb

open Lean Elab Command Meta Term

/-- Fuel ceiling for recursive encode/decode/hash traversal (guarantees termination on hostile JSON). -/
def maxFactDepth : Nat := 256

/-- Structured decode failure with field path. -/
structure DecodeError where
  code   : String
  path   : List String := []
  detail : String := ""
  deriving Repr, BEq, DecidableEq

namespace DecodeError
def maxDepthExceeded : DecodeError :=
  { code := "fact.max_depth", detail := s!"exceeded maximum nesting depth ({maxFactDepth})" }
def atField (e : DecodeError) (f : String) : DecodeError := { e with path := f :: e.path }
def atIndex (e : DecodeError) (i : Nat) : DecodeError := { e with path := s!"[{i}]" :: e.path }
def message (e : DecodeError) : String :=
  let p := if e.path.isEmpty then "" else s!" at {String.intercalate "." e.path}"
  if e.detail.isEmpty then s!"{e.code}{p}" else s!"{e.code}{p}: {e.detail}"
instance : ToString DecodeError := ⟨DecodeError.message⟩
end DecodeError

-- ============================================================================
-- Exact Decimal Parsing (JS 53-bit safe)
-- ============================================================================

def parseNatStrict? (raw : String) : Option Nat :=
  let cs := raw.toList
  if cs.isEmpty then none
  else
    let res := cs.foldl (fun acc c =>
      match acc with
      | none => none
      | some v => let d := c.toNat; if 48 ≤ d && d ≤ 57 then some (v * 10 + (d - 48)) else none) (some 0)
    match res with
    | some n => if toString n == raw then some n else none
    | none => none

def parseIntStrict? (raw : String) : Option Int :=
  match raw.toList with
  | '-' :: rest =>
    match parseNatStrict? (String.ofList rest) with
    | some n => if n == 0 then none else some (-Int.ofNat n)
    | none => none
  | _ => (parseNatStrict? raw).map Int.ofNat

def decodeExactInt : Lean.Json → Except DecodeError Int
  | .str s => match parseIntStrict? s with
    | some i => .ok i
    | none => .error { code := "fact.invalid_int", detail := s!"non-canonical integer string: {s}" }
  | .num n =>
    if n.exponent == 0 then .ok n.mantissa
    else .error { code := "fact.invalid_int", detail := "fractional/scientific number rejected for exact integer" }
  | _ => .error { code := "fact.expected_int" }

def decodeExactNat (j : Lean.Json) : Except DecodeError Nat := do
  let i ← decodeExactInt j
  if i < 0 then throw { code := "fact.negative_nat", detail := s!"negative Nat: {i}" }
  return i.toNat

-- ============================================================================
-- Structural `FactType` & `FactGraph` (Inspectable Schema Metadata)
-- ============================================================================

mutual
  structure FactFieldDef where
    name       : String
    schema     : FactType
    hasDefault : Bool := false
    deriving Repr, BEq

  structure FactCtorDef where
    tag    : String
    fields : Array FactFieldDef
    deriving Repr, BEq

  inductive FactType where
    | unit | bool | string | nat | int
    | uint8 | uint16 | uint32 | uint64
    | int8 | int16 | int32 | int64
    | float64Bits | bytes | digest | timestamp
    | option (elem : FactType)
    | list (elem : FactType)
    | array (elem : FactType)
    | prod (fst snd : FactType)
    | sum2 (inl inr : FactType)
    | map (key val : FactType)
    | refined (base : FactType)
    | sigma (tagType : FactType)
    | record (fields : Array FactFieldDef)
    | sum (ctors : Array FactCtorDef)
    | ref (target : Ontology.TypeId)
    deriving Repr, BEq
end

private def tidToJson (tid : Ontology.TypeId) : Lean.Json :=
  .mkObj [("pkg", .str tid.packageName), ("name", .str tid.name)]

private def tidFromJson (j : Lean.Json) : Except String Ontology.TypeId := do
  return { packageName := ← j.getObjValAs? String "pkg", name := ← j.getObjValAs? String "name" }

private def primFactTypes : Array (String × FactType) := #[
  ("unit", .unit), ("bool", .bool), ("string", .string), ("nat", .nat), ("int", .int),
  ("uint8", .uint8), ("uint16", .uint16), ("uint32", .uint32), ("uint64", .uint64),
  ("int8", .int8), ("int16", .int16), ("int32", .int32), ("int64", .int64),
  ("float64Bits", .float64Bits), ("bytes", .bytes), ("digest", .digest), ("timestamp", .timestamp)
]

private def mkObjKind (k : String) (rest : List (String × Lean.Json) := []) : Lean.Json :=
  .mkObj (("kind", .str k) :: rest)

mutual
  partial def FactFieldDef.toJson (f : FactFieldDef) : Lean.Json :=
    .mkObj ([("name", .str f.name), ("schema", f.schema.toJson)] ++ if f.hasDefault then [("hasDefault", .bool true)] else [])
  partial def FactCtorDef.toJson (c : FactCtorDef) : Lean.Json :=
    .mkObj [("tag", .str c.tag), ("fields", .arr (c.fields.map FactFieldDef.toJson))]
  partial def FactType.toJson : FactType → Lean.Json
    | .option e => mkObjKind "option" [("elem", e.toJson)]
    | .list e => mkObjKind "list" [("elem", e.toJson)]
    | .array e => mkObjKind "array" [("elem", e.toJson)]
    | .prod a b => mkObjKind "prod" [("fst", a.toJson), ("snd", b.toJson)]
    | .sum2 a b => mkObjKind "sum2" [("inl", a.toJson), ("inr", b.toJson)]
    | .map k v => mkObjKind "map" [("key", k.toJson), ("val", v.toJson)]
    | .refined b => mkObjKind "refined" [("base", b.toJson)]
    | .sigma t => mkObjKind "sigma" [("tag", t.toJson)]
    | .record fs => mkObjKind "record" [("fields", .arr (fs.map FactFieldDef.toJson))]
    | .sum cs => mkObjKind "sum" [("ctors", .arr (cs.map FactCtorDef.toJson))]
    | .ref tid => mkObjKind "ref" [("target", tidToJson tid)]
    | d => mkObjKind ((primFactTypes.find? (·.2 == d)).map (·.1) |>.getD "unit")
end

mutual
  partial def FactFieldDef.fromJson (j : Lean.Json) : Except String FactFieldDef := do
    return { name := ← j.getObjValAs? String "name", schema := ← FactType.fromJson (← j.getObjVal? "schema"), hasDefault := (j.getObjValAs? Bool "hasDefault").toOption.getD false }
  partial def FactCtorDef.fromJson (j : Lean.Json) : Except String FactCtorDef := do
    return { tag := ← j.getObjValAs? String "tag", fields := ← (← j.getObjValAs? (Array Lean.Json) "fields").mapM FactFieldDef.fromJson }
  partial def FactType.fromJson (j : Lean.Json) : Except String FactType := do
    let kind ← j.getObjValAs? String "kind"
    if let some (_, ft) := primFactTypes.find? (·.1 == kind) then return ft
    let sub (k : String) := j.getObjVal? k >>= FactType.fromJson
    match kind with
    | "option" => .option <$> sub "elem" | "list" => .list <$> sub "elem" | "array" => .array <$> sub "elem"
    | "prod" => return .prod (← sub "fst") (← sub "snd") | "sum2" => return .sum2 (← sub "inl") (← sub "inr")
    | "map" => return .map (← sub "key") (← sub "val") | "refined" => .refined <$> sub "base" | "sigma" => .sigma <$> sub "tag"
    | "record" => .record <$> ((← j.getObjValAs? (Array Lean.Json) "fields").mapM FactFieldDef.fromJson)
    | "sum" => .sum <$> ((← j.getObjValAs? (Array Lean.Json) "ctors").mapM FactCtorDef.fromJson)
    | "ref" => .ref <$> (j.getObjVal? "target" >>= tidFromJson)
    | other => throw s!"unknown FactType kind: {other}"
end

structure FactGraph where
  root : FactType
  defs : Std.TreeMap Ontology.TypeId FactType := {}

namespace FactGraph
def toJson (g : FactGraph) : Lean.Json :=
  let entries := g.defs.toList.map fun (tid, d) => Lean.Json.mkObj [("id", tidToJson tid), ("def", d.toJson)]
  .mkObj [("root", g.root.toJson), ("defs", .arr entries.toArray)]

def fromJson (j : Lean.Json) : Except String FactGraph := do
  let root ← FactType.fromJson (← j.getObjVal? "root")
  let arr ← j.getObjValAs? (Array Lean.Json) "defs"
  let mut defs : Std.TreeMap Ontology.TypeId FactType := {}
  for e in arr do
    defs := defs.insert (← tidFromJson (← e.getObjVal? "id")) (← FactType.fromJson (← e.getObjVal? "def"))
  return { root, defs }

def fingerprint (g : FactGraph) : Digest := Digest.hashString g.toJson.compress
end FactGraph

-- ============================================================================
-- `Fact α` Typeclass & Built-In Instances (Scalars, Containers, Refinements, Sigma, Epistemic)
-- ============================================================================

/-- Core strong-fact typeclass (`Principle 1`). Every storable row value implements `Fact`. -/
class Fact (α : Type) where
  typeId     : Ontology.TypeId
  factType   : FactType
  typeDefs   : Std.TreeMap Ontology.TypeId FactType → Std.TreeMap Ontology.TypeId FactType := id
  encodeJson : Nat → α → Lean.Json
  decodeJson : Nat → Lean.Json → Except DecodeError α
  digest     : Nat → α → Digest

namespace Fact
def toJson [Fact α] (a : α) : Lean.Json := Fact.encodeJson maxFactDepth a
def fromJson [Fact α] (j : Lean.Json) : Except DecodeError α := Fact.decodeJson maxFactDepth j
def toJsonString [Fact α] (a : α) : String := (toJson a).compress
def fromJsonString [Fact α] (s : String) : Except DecodeError α := do
  let j ← (Lean.Json.parse s).mapError fun e => { code := "fact.invalid_json", detail := e }
  fromJson j
def digestOf [Fact α] (a : α) : Digest := Fact.digest maxFactDepth a
def graph (α : Type) [Fact α] : FactGraph := { root := Fact.factType (α := α), defs := Fact.typeDefs (α := α) {} }
end Fact

private def primTid (name : String) : Ontology.TypeId := { packageName := "leandb.prim", name }
private def hashScalar (tag : String) (payload : ByteArray) : Digest := Digest.hashBytes ((tag ++ ":").toUTF8 ++ payload)

@[instance_reducible]
private def mkUIntFact (name tag : String) (ft : FactType) (maxV : Nat) (asStr : Bool)
    (toN : α → Nat) (ofN : Nat → α) : Fact α where
  typeId := primTid name; factType := ft
  encodeJson _ v := if asStr then .str (toString (toN v)) else .num ⟨Int.ofNat (toN v), 0⟩
  decodeJson _ j := do
    let n ← decodeExactNat j
    if n > maxV then throw { code := "fact.out_of_range", detail := s!"{name} overflow: {n}" }
    return ofN n
  digest _ v := hashScalar tag (toString (toN v)).toUTF8

@[instance_reducible]
private def mkIntFact (name tag : String) (ft : FactType) (lo hi : Int) (asStr : Bool)
    (toI : α → Int) (ofI : Int → α) : Fact α where
  typeId := primTid name; factType := ft
  encodeJson _ v := if asStr then .str (toString (toI v)) else .num ⟨toI v, 0⟩
  decodeJson _ j := do
    let i ← decodeExactInt j
    if i < lo || i > hi then throw { code := "fact.out_of_range", detail := s!"{name} overflow: {i}" }
    return ofI i
  digest _ v := hashScalar tag (toString (toI v)).toUTF8

instance : Fact Unit := ⟨primTid "Unit", .unit, id, fun _ _ => .null, fun _ => fun | .null => .ok () | _ => .error { code := "fact.expected_null" }, fun _ _ => hashScalar "unit" ByteArray.empty⟩
instance : Fact Bool := ⟨primTid "Bool", .bool, id, fun _ b => .bool b, fun _ => fun | .bool b => .ok b | _ => .error { code := "fact.expected_bool" }, fun _ b => hashScalar "bool" (if b then "1".toUTF8 else "0".toUTF8)⟩
instance : Fact String := ⟨primTid "String", .string, id, fun _ s => .str s, fun _ => fun | .str s => .ok s | _ => .error { code := "fact.expected_string" }, fun _ s => hashScalar "string" s.toUTF8⟩
instance : Fact Nat := ⟨primTid "Nat", .nat, id, fun _ n => .str (toString n), fun _ j => decodeExactNat j, fun _ n => hashScalar "nat" (toString n).toUTF8⟩
instance : Fact Int := ⟨primTid "Int", .int, id, fun _ i => .str (toString i), fun _ j => decodeExactInt j, fun _ i => hashScalar "int" (toString i).toUTF8⟩
instance : Fact UInt8 := mkUIntFact "UInt8" "u8" .uint8 255 false UInt8.toNat Nat.toUInt8
instance : Fact UInt16 := mkUIntFact "UInt16" "u16" .uint16 65535 false UInt16.toNat Nat.toUInt16
instance : Fact UInt32 := mkUIntFact "UInt32" "u32" .uint32 4294967295 false UInt32.toNat Nat.toUInt32
instance : Fact UInt64 := mkUIntFact "UInt64" "u64" .uint64 18446744073709551615 true UInt64.toNat Nat.toUInt64
instance : Fact Int8 := mkIntFact "Int8" "i8" .int8 (-128) 127 false Int8.toInt Int8.ofInt
instance : Fact Int16 := mkIntFact "Int16" "i16" .int16 (-32768) 32767 false Int16.toInt Int16.ofInt
instance : Fact Int32 := mkIntFact "Int32" "i32" .int32 (-2147483648) 2147483647 false Int32.toInt Int32.ofInt
instance : Fact Int64 := mkIntFact "Int64" "i64" .int64 (-9223372036854775808) 9223372036854775807 true Int64.toInt Int64.ofInt
instance : Fact Timestamp := mkIntFact "Timestamp" "ts" .timestamp (-9223372036854775808) 9223372036854775807 true (·.epochMillis.toInt) (⟨Int64.ofInt ·⟩)

instance : Fact Float64Bits where
  typeId := primTid "Float64Bits"; factType := .float64Bits
  encodeJson _ v := .str v.toHex
  decodeJson _ | .str s => (Float64Bits.ofHex? s).elim (.error { code := "fact.invalid_float64bits", detail := s }) .ok | _ => .error { code := "fact.expected_string" }
  digest _ v := hashScalar "f64" v.toHex.toUTF8

instance : Fact Float where
  typeId := primTid "Float"; factType := .float64Bits
  encodeJson _ v := .str (Float64Bits.ofFloat v).toHex
  decodeJson _ | .str s => (Float64Bits.ofHex? s).elim (.error { code := "fact.invalid_float", detail := s }) (fun b => .ok b.toFloat) | _ => .error { code := "fact.expected_string" }
  digest _ v := hashScalar "f64" (Float64Bits.ofFloat v).toHex.toUTF8

instance : Fact ByteArray where
  typeId := primTid "ByteArray"; factType := .bytes
  encodeJson _ bs := .str (base64UrlEncode bs)
  decodeJson _ | .str s => (base64UrlDecode s).mapError ({ code := "fact.invalid_base64url", detail := · }) | _ => .error { code := "fact.expected_string" }
  digest _ bs := hashScalar "bytes" bs

instance : Fact Digest where
  typeId := primTid "Digest"; factType := .digest
  encodeJson _ d := .str d.hex
  decodeJson _ | .str s => (Digest.ofHex? s).elim (.error { code := "fact.invalid_digest", detail := s }) .ok | _ => .error { code := "fact.expected_string" }
  digest _ d := hashScalar "digest" d.toBytes

-- Checked Ontology primitives (note: Password and PasswordHash deliberately have NO Fact instance!)
@[instance_reducible]
private def checkedStrFact (name : String) (parse : String → Ontology.Validation α) (proj : α → String) : Fact α where
  typeId := { packageName := "leandb.ontology", name }; factType := .string
  encodeJson _ v := .str (proj v)
  decodeJson _ | .str s => (parse s).mapError (fun es => { code := es.first.code, detail := s!"invalid {name}" }) | _ => .error { code := "fact.expected_string" }
  digest _ v := hashScalar s!"ontology.{name}" (proj v).toUTF8

instance : Fact Ontology.Name := checkedStrFact "Name" Ontology.Name.parse Ontology.Name.value
instance : Fact Ontology.Title := checkedStrFact "Title" Ontology.Title.parse Ontology.Title.value
instance : Fact Ontology.Text := checkedStrFact "Text" Ontology.Text.parse Ontology.Text.value
instance : Fact Ontology.Email := checkedStrFact "Email" Ontology.Email.parse Ontology.Email.value
instance : Fact Ontology.Instant where
  typeId := { packageName := "leandb.ontology", name := "Instant" }; factType := .int64
  encodeJson _ v := .str (toString v.value)
  decodeJson _ j := do let i ← decodeExactInt j; (Ontology.Instant.ofEpochSeconds i).mapError ({ code := ·.first.code })
  digest _ v := hashScalar "ontology.Instant" (toString v.value).toUTF8

private def withFuel (fuel : Nat) (k : Nat → Except DecodeError α) : Except DecodeError α :=
  match fuel with | 0 => .error .maxDepthExceeded | f + 1 => k f

private def reqField (m : Std.TreeMap.Raw String Lean.Json) (k : String) : Except DecodeError Lean.Json :=
  (m.get? k).elim (.error { code := "fact.missing_field", path := [k] }) .ok

private def depthExceededJson : Lean.Json :=
  Lean.Json.mkObj [("$leandb_max_depth", .bool true)]

partial def jsonHasDepthSentinel : Lean.Json → Bool
  | .obj m => (m.get? "$leandb_max_depth" == some (.bool true)) || m.toList.any (fun (_, v) => jsonHasDepthSentinel v)
  | .arr xs => xs.any jsonHasDepthSentinel
  | _ => false

private def withFuelEnc (fuel : Nat) (k : Nat → Lean.Json) : Lean.Json :=
  match fuel with | 0 => depthExceededJson | f + 1 => k f

private def withFuelDig (fuel : Nat) (k : Nat → Digest) : Digest :=
  match fuel with | 0 => Digest.tagged "max_depth" #[] | f + 1 => k f

instance [Fact α] : Fact (Option α) where
  typeId := primTid s!"Option({(Fact.typeId (α := α)).name})"; factType := .option (Fact.factType (α := α)); typeDefs := Fact.typeDefs (α := α)
  encodeJson fuel | none => .null | some a => withFuelEnc fuel fun f => .mkObj [("$some", Fact.encodeJson f a)]
  decodeJson fuel
    | .null => .ok none
    | .obj m => withFuel fuel fun f => (reqField m "$some") >>= fun v => some <$> Fact.decodeJson f v
    | _ => .error { code := "fact.expected_option" }
  digest fuel | none => Digest.tagged "option.none" #[] | some a => withFuelDig fuel fun f => Digest.tagged "option.some" #[Fact.digest f a]

instance [Fact α] : Fact (Array α) where
  typeId := primTid s!"Array({(Fact.typeId (α := α)).name})"; factType := .array (Fact.factType (α := α)); typeDefs := Fact.typeDefs (α := α)
  encodeJson fuel xs := match fuel with | 0 => depthExceededJson | f + 1 => .arr (xs.map (Fact.encodeJson f))
  decodeJson fuel
    | .arr es => withFuel fuel fun f => (List.range es.size).foldlM (init := Array.mkEmpty es.size) fun acc i =>
        acc.push <$> (Fact.decodeJson f es[i]!).mapError (·.atIndex i)
    | _ => .error { code := "fact.expected_array" }
  digest fuel xs := withFuelDig fuel fun f => Digest.tagged "array" (xs.map (Fact.digest f))

instance [Fact α] : Fact (List α) where
  typeId := primTid s!"List({(Fact.typeId (α := α)).name})"; factType := .list (Fact.factType (α := α)); typeDefs := Fact.typeDefs (α := α)
  encodeJson fuel xs := Fact.encodeJson fuel xs.toArray
  decodeJson fuel j := Array.toList <$> Fact.decodeJson (α := Array α) fuel j
  digest fuel xs := withFuelDig fuel fun f => Digest.tagged "list" (xs.toArray.map (Fact.digest f))

instance [Fact α] [Fact β] : Fact (α × β) where
  typeId := primTid s!"Prod({(Fact.typeId (α := α)).name},{(Fact.typeId (α := β)).name})"; factType := .prod (Fact.factType (α := α)) (Fact.factType (α := β)); typeDefs m := Fact.typeDefs (α := β) (Fact.typeDefs (α := α) m)
  encodeJson fuel p := withFuelEnc fuel fun f => .arr #[Fact.encodeJson f p.1, Fact.encodeJson f p.2]
  decodeJson fuel
    | .arr es => withFuel fuel fun f => if h : es.size = 2 then return (← (Fact.decodeJson f es[0]).mapError (·.atIndex 0), ← (Fact.decodeJson f es[1]).mapError (·.atIndex 1)) else .error { code := "fact.expected_pair" }
    | _ => .error { code := "fact.expected_pair" }
  digest fuel p := withFuelDig fuel fun f => Digest.tagged "prod" #[Fact.digest f p.1, Fact.digest f p.2]

instance [Fact α] [Fact β] : Fact (Sum α β) where
  typeId := primTid s!"Sum({(Fact.typeId (α := α)).name},{(Fact.typeId (α := β)).name})"; factType := .sum2 (Fact.factType (α := α)) (Fact.factType (α := β)); typeDefs m := Fact.typeDefs (α := β) (Fact.typeDefs (α := α) m)
  encodeJson fuel | .inl a => withFuelEnc fuel fun f => .mkObj [("$tag", .str "inl"), ("val", Fact.encodeJson f a)]
                  | .inr b => withFuelEnc fuel fun f => .mkObj [("$tag", .str "inr"), ("val", Fact.encodeJson f b)]
  decodeJson fuel
    | .obj m => withFuel fuel fun f => match m.get? "$tag", m.get? "val" with
      | some (.str "inl"), some v => .inl <$> (Fact.decodeJson f v).mapError (·.atField "val")
      | some (.str "inr"), some v => .inr <$> (Fact.decodeJson f v).mapError (·.atField "val")
      | _, _ => .error { code := "fact.expected_sum" }
    | _ => .error { code := "fact.expected_sum" }
  digest fuel | .inl a => withFuelDig fuel fun f => Digest.tagged "sum.inl" #[Fact.digest f a]
              | .inr b => withFuelDig fuel fun f => Digest.tagged "sum.inr" #[Fact.digest f b]

instance [Fact ε] [Fact α] : Fact (Except ε α) where
  typeId := primTid s!"Except({(Fact.typeId (α := ε)).name},{(Fact.typeId (α := α)).name})"; factType := .sum2 (Fact.factType (α := ε)) (Fact.factType (α := α)); typeDefs m := Fact.typeDefs (α := α) (Fact.typeDefs (α := ε) m)
  encodeJson fuel | .error e => withFuelEnc fuel fun f => .mkObj [("$tag", .str "error"), ("val", Fact.encodeJson f e)]
                  | .ok a => withFuelEnc fuel fun f => .mkObj [("$tag", .str "ok"), ("val", Fact.encodeJson f a)]
  decodeJson fuel
    | .obj m => withFuel fuel fun f => match m.get? "$tag", m.get? "val" with
      | some (.str "error"), some v => .error <$> (Fact.decodeJson f v).mapError (·.atField "val")
      | some (.str "ok"), some v => .ok <$> (Fact.decodeJson f v).mapError (·.atField "val")
      | _, _ => .error { code := "fact.expected_except" }
    | _ => .error { code := "fact.expected_except" }
  digest fuel | .error e => withFuelDig fuel fun f => Digest.tagged "except.error" #[Fact.digest f e]
              | .ok a => withFuelDig fuel fun f => Digest.tagged "except.ok" #[Fact.digest f a]

instance [Ord κ] [Fact κ] [Fact ν] : Fact (Std.TreeMap κ ν) where
  typeId := primTid s!"Map({(Fact.typeId (α := κ)).name},{(Fact.typeId (α := ν)).name})"; factType := .map (Fact.factType (α := κ)) (Fact.factType (α := ν)); typeDefs m := Fact.typeDefs (α := ν) (Fact.typeDefs (α := κ) m)
  encodeJson fuel mp := Fact.encodeJson fuel mp.toList
  decodeJson fuel j := (Fact.decodeJson (α := List (κ × ν)) fuel j) >>= fun es =>
    es.foldlM (init := ({} : Std.TreeMap κ ν)) fun out (k, v) =>
      if out.contains k then .error { code := "fact.duplicate_map_key" } else .ok (out.insert k v)
  digest fuel mp := withFuelDig fuel fun f => Digest.tagged "map" (mp.toList.toArray.map fun (k, v) => Digest.tagged "kv" #[Fact.digest f k, Fact.digest f v])

instance [Fact α] (P : α → Prop) [∀ x, Decidable (P x)] : Fact { x : α // P x } where
  typeId := primTid s!"Subtype({(Fact.typeId (α := α)).name})"; factType := .refined (Fact.factType (α := α)); typeDefs := Fact.typeDefs (α := α)
  encodeJson fuel x := Fact.encodeJson fuel x.val
  decodeJson fuel j := do let v ← Fact.decodeJson (α := α) fuel j; if h : P v then return ⟨v, h⟩ else throw { code := "fact.refinement_failed", detail := "stored value failed subtype predicate" }
  digest fuel x := Fact.digest fuel x.val

instance (n : Nat) : Fact (Fin n) where
  typeId := primTid s!"Fin({n})"; factType := .refined .nat
  encodeJson _ x := .num ⟨Int.ofNat x.val, 0⟩
  decodeJson _ j := do let k ← decodeExactNat j; if h : k < n then return ⟨k, h⟩ else throw { code := "fact.fin_out_of_bounds", detail := s!"{k} ≥ {n}" }
  digest _ x := hashScalar s!"fin:{n}" (toString x.val).toUTF8

instance [Fact κ] (β : κ → Type) [∀ k, Fact (β k)] : Fact ((k : κ) × β k) where
  typeId := primTid s!"Sigma({(Fact.typeId (α := κ)).name})"; factType := .sigma (Fact.factType (α := κ)); typeDefs := Fact.typeDefs (α := κ)
  encodeJson fuel s := withFuelEnc fuel fun f => .mkObj [("fst", Fact.encodeJson f s.1), ("snd", Fact.encodeJson f s.2)]
  decodeJson fuel
    | .obj m => withFuel fuel fun f => do
      let k ← (Fact.decodeJson (α := κ) f (← reqField m "fst")).mapError (·.atField "fst")
      return ⟨k, ← (Fact.decodeJson (α := β k) f (← reqField m "snd")).mapError (·.atField "snd")⟩
    | _ => .error { code := "fact.expected_object" }
  digest fuel s := withFuelDig fuel fun f => Digest.tagged "sigma" #[Fact.digest f s.1, Fact.digest f s.2]

instance [Fact α] : Fact (Epistemic α) where
  typeId := primTid s!"Epistemic({(Fact.typeId (α := α)).name})"; typeDefs := Fact.typeDefs (α := α)
  factType := .sum #[{ tag := "verified", fields := #[{ name := "val", schema := Fact.factType (α := α) }, { name := "source", schema := .string }, { name := "observedAt", schema := .timestamp }] }, { tag := "unconfirmed", fields := #[{ name := "val", schema := Fact.factType (α := α) }, { name := "note", schema := .string }] }, { tag := "unknown", fields := #[] }]
  encodeJson fuel
    | .verified v s t => withFuelEnc fuel fun f => .mkObj [("$tag", .str "verified"), ("val", Fact.encodeJson f v), ("source", .str s), ("observedAt", Fact.encodeJson f t)]
    | .unconfirmed v n => withFuelEnc fuel fun f => .mkObj [("$tag", .str "unconfirmed"), ("val", Fact.encodeJson f v), ("note", .str n)]
    | .unknown => .mkObj [("$tag", .str "unknown")]
  decodeJson fuel
    | .obj m => withFuel fuel fun f => match m.get? "$tag" with
      | some (.str "verified") => do
        return .verified (← (Fact.decodeJson f (← reqField m "val")).mapError (·.atField "val"))
                         (← (Fact.decodeJson f (← reqField m "source")).mapError (·.atField "source"))
                         (← (Fact.decodeJson f (← reqField m "observedAt")).mapError (·.atField "observedAt"))
      | some (.str "unconfirmed") => do
        return .unconfirmed (← (Fact.decodeJson f (← reqField m "val")).mapError (·.atField "val"))
                            (← (Fact.decodeJson f (← reqField m "note")).mapError (·.atField "note"))
      | some (.str "unknown") => return .unknown
      | _ => .error { code := "fact.invalid_epistemic" }
    | _ => .error { code := "fact.expected_object" }
  digest fuel
    | .verified v s t => withFuelDig fuel fun f => Digest.tagged "epistemic.verified" #[Fact.digest f v, Fact.digest f s, Fact.digest f t]
    | .unconfirmed v n => withFuelDig fuel fun f => Digest.tagged "epistemic.unconfirmed" #[Fact.digest f v, Fact.digest f n]
    | .unknown => Digest.tagged "epistemic.unknown" #[]

-- ============================================================================
-- JSON Object Helpers for Derived `Fact` Instances
-- ============================================================================

def expectJsonObj : Lean.Json → Except DecodeError (Std.TreeMap.Raw String Lean.Json)
  | .obj m => .ok m
  | _ => .error { code := "fact.expected_object" }

def decodeFieldWith (m : Std.TreeMap.Raw String Lean.Json) (name : String)
    (dec : Lean.Json → Except DecodeError α) (defVal? : Option α := none) : Except DecodeError α :=
  match m.get? name with
  | some v => (dec v).mapError (fun e => DecodeError.atField e name)
  | none => match defVal? with
    | some d => .ok d
    | none => .error { code := "fact.missing_field", path := [name] }

def rejectUnknownKeys (m : Std.TreeMap.Raw String Lean.Json) (allowed : Array String) : Except DecodeError Unit := do
  for (k, _) in m.toList do
    if !allowed.contains k then
      throw { code := "fact.unknown_field", path := [k], detail := s!"unexpected field '{k}'" }

-- ============================================================================
-- Static Purity Guard & `deriving Fact` Handler (Structures, Sums, Recursive, Mutual, Erased Proofs)
-- ============================================================================

private def forbiddenFactTypes : Array Name :=
  #[``IO, ``BaseIO, ``EIO, ``EST, ``ST, ``IO.Ref, ``ST.Ref, ``Std.Mutex, ``Task,
    ``Ontology.Password, ``Ontology.PasswordHash]

/-- Reject function closures, `IO`/mutable refs, and forbidden secret types in non-`Prop` fields. -/
partial def checkFactFieldType (fieldName : String) (ty : Expr) : MetaM Unit := do
  let ty ← whnf ty
  if ty.isForall then
    throwError "deriving Fact rejects function closure in field '{fieldName}': {ty}"
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  if let .const c _ := fn then
    if forbiddenFactTypes.contains c then
      throwError "deriving Fact rejects impure/secret type '{c}' in field '{fieldName}'"
    -- Permit `Subtype` / `Sigma` / `Fin` predicates/families without rejecting their Prop/Type-level arguments
    if c == ``Subtype || c == ``Sigma || c == ``Fin then
      if let some a0 := args[0]? then
        if (← inferType a0).isSort then checkFactFieldType fieldName a0
      return
  for arg in args do
    let argTy ← inferType arg
    if argTy.isSort then
      unless ← isProp arg do checkFactFieldType fieldName arg

private def mentionsClique (clique : Array Name) (e : Expr) : Bool :=
  (e.find? fun | .const c _ => clique.contains c | _ => false).isSome

private def delabTyped (e : Expr) : MetaM Term :=
  withOptions (fun o => o.setBool `pp.funBinderTypes true) do
    PrettyPrinter.delab e

private partial def mkRecCode (clique : Array Name) (encName decName digName : Name → Name)
    (fuelId : Ident) (ty : Expr) : TermElabM (Term × Term × Term × Term) := do
  -- Returns `(factTypeTerm, encFn : α → Json, decFn : Json → Except DecodeError α, digFn : α → Digest)`
  if !mentionsClique clique ty then
    let stx ← delabTyped ty
    return (← `(Fact.factType (α := $stx)),
            ← `(Fact.encodeJson $fuelId),
            ← `(Fact.decodeJson (α := $stx) $fuelId),
            ← `(Fact.digest $fuelId))
  let ty ← whnf ty
  let fn := ty.getAppFn
  let args := ty.getAppArgs
  if let .const c _ := fn then
    if clique.contains c then
      let eId := mkIdent (encName c); let dId := mkIdent (decName c); let gId := mkIdent (digName c)
      return (← `(FactType.ref { packageName := "leandb.user", name := $(quote c.toString) }),
              ← `($eId $fuelId), ← `($dId $fuelId), ← `($gId $fuelId))
    if c == ``Array && args.size == 1 then
      let (ft, ef, df, gf) ← mkRecCode clique encName decName digName fuelId args[0]!
      return (← `(FactType.array $ft),
              ← `(fun xs => Lean.Json.arr (xs.map $ef)),
              ← `(fun
                | Lean.Json.arr es => do
                  let mut out := Array.mkEmpty es.size
                  for i in [:es.size] do
                    out := out.push (← ($df es[i]!).mapError (fun e => DecodeError.atIndex e i))
                  return out
                | _ => Except.error ({ code := "fact.expected_array" } : DecodeError)),
              ← `(fun xs => Digest.tagged "array" (xs.map $gf)))
    if c == ``List && args.size == 1 then
      let (ft, ef, df, gf) ← mkRecCode clique encName decName digName fuelId args[0]!
      return (← `(FactType.list $ft),
              ← `(fun xs => Lean.Json.arr (xs.toArray.map $ef)),
              ← `(fun
                | Lean.Json.arr es => do
                  let mut out := Array.mkEmpty es.size
                  for i in [:es.size] do
                    out := out.push (← ($df es[i]!).mapError (fun e => DecodeError.atIndex e i))
                  return out.toList
                | _ => Except.error ({ code := "fact.expected_array" } : DecodeError)),
              ← `(fun xs => Digest.tagged "list" (xs.toArray.map $gf)))
    if c == ``Option && args.size == 1 then
      let (ft, ef, df, gf) ← mkRecCode clique encName decName digName fuelId args[0]!
      return (← `(FactType.option $ft),
              ← `(fun | none => Lean.Json.null | some x => Lean.Json.mkObj [("$some", $ef x)]),
              ← `(fun | Lean.Json.null => Except.ok none | Lean.Json.obj m => (match m.get? "$some" with | some v => some <$> $df v | none => Except.error ({ code := "fact.expected_option" } : DecodeError)) | _ => Except.error ({ code := "fact.expected_option" } : DecodeError)),
              ← `(fun | none => Digest.tagged "option.none" #[] | some x => Digest.tagged "option.some" #[$gf x]))
    if c == ``Prod && args.size == 2 then
      let (ft1, ef1, df1, gf1) ← mkRecCode clique encName decName digName fuelId args[0]!
      let (ft2, ef2, df2, gf2) ← mkRecCode clique encName decName digName fuelId args[1]!
      return (← `(FactType.prod $ft1 $ft2),
              ← `(fun p => Lean.Json.arr #[$ef1 p.1, $ef2 p.2]),
              ← `(fun | Lean.Json.arr es => if h : es.size = 2 then return (← ($df1 es[0]).mapError (fun e => DecodeError.atIndex e 0), ← ($df2 es[1]).mapError (fun e => DecodeError.atIndex e 1)) else Except.error ({ code := "fact.expected_pair" } : DecodeError) | _ => Except.error ({ code := "fact.expected_pair" } : DecodeError)),
              ← `(fun p => Digest.tagged "prod" #[$gf1 p.1, $gf2 p.2]))
  throwError "deriving Fact: unsupported nested recursive container in type {ty}"

/-- Derive `Fact` for a single or mutually recursive clique of `structure` / `inductive` types,
    supporting native defaults, erased decidable `Prop` proof fields, nested recursive containers,
    and polymorphic type parameters. -/
def mkFactDerivingHandler (declNames : Array Name) : CommandElabM Bool := do
  if declNames.isEmpty then return false
  let env ← getEnv
  for d in declNames do
    let some (.inductInfo _) := env.find? d | return false

  let clique := declNames
  let curNs ← getCurrNamespace
  let isMut : Bool := decide (clique.size > 1)
  let encName (n : Name) : Name := (n.replacePrefix curNs .anonymous) ++ `_factEnc
  let decName (n : Name) : Name := (n.replacePrefix curNs .anonymous) ++ `_factDec
  let digName (n : Name) : Name := (n.replacePrefix curNs .anonymous) ++ `_factDig

  let mut isRecClique := isMut
  for d in clique do
    let some (.inductInfo indVal) := env.find? d | continue
    for cn in indVal.ctors do
      let some (.ctorInfo ci) := env.find? cn | continue
      let hit ← liftTermElabM <| forallTelescopeReducing ci.type fun xs _ => do
        for x in xs[indVal.numParams:] do
          if mentionsClique clique (← inferType x) then return true
        return false
      if hit then isRecClique := true

  let mut encDefs : Array Command := #[]
  let mut decDefs : Array Command := #[]
  let mut digDefs : Array Command := #[]
  let mut instCmds : Array Command := #[]
  let mut cliqueTypeDefPairs : Array (Name × Term × Term) := #[]
  let mut allDepRegTerms : Array Term := #[]
  let fuelId := mkIdent `_fuel
  let objId := mkIdent `_obj

  for d in clique do
    let some (.inductInfo indVal) := env.find? d | continue
    let isStruct := isStructure env d
    let tidStr := d.toString
    let tidTerm ← liftTermElabM `({ packageName := "leandb.user", name := $(quote tidStr) : Ontology.TypeId })

    let (paramBinders, typeAppTerm, ctorSpecs) ← liftTermElabM <|
      forallTelescopeReducing indVal.type fun paramFVars _ => do
        let pFVars := paramFVars[:indVal.numParams].toArray
        let mut pBinders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
        let mut pIdents : Array Ident := #[]
        for pf in pFVars do
          let ld ← pf.fvarId!.getDecl
          let pid := mkIdent ld.userName
          let pty ← PrettyPrinter.delab ld.type
          pBinders := pBinders.push (← `(bracketedBinder| ($pid:ident : $pty)))
          if ld.type.isSort then pBinders := pBinders.push (← `(bracketedBinder| [Fact $pid]))
          pIdents := pIdents.push pid
        let dIdent := mkIdent d
        let pTerms : Array Term := pIdents.map fun i => ⟨i.raw⟩
        let typeApp ← if pTerms.isEmpty then `($dIdent) else `($dIdent $pTerms*)
        let mut specs : Array (Name × String × Array (Name × Term × Bool × Term × Term × Term × Term × Option Term × Bool)) := #[]
        for cn in indVal.ctors do
          let some (.ctorInfo ci) := env.find? cn | throwError "missing ctor {cn}"
          let tag := match cn with | .str _ s => s | _ => cn.toString
          let fieldSpecs ← forallTelescopeReducing (← instantiateForall ci.type pFVars) fun fVars _ => do
            let mut out := #[]
            for f in fVars do
              let ld ← f.fvarId!.getDecl
              let fn := ld.userName
              let fty ← inferType f
              if ← isProp fty then
                if (← synthInstance? (← mkAppM ``Decidable #[fty])).isNone then
                  throwError "deriving Fact: proof field '{d}.{fn}' has non-decidable Prop type: {fty}"
                let ftyStx ← delabTyped fty
                let dummy ← `(FactType.unit)
                out := out.push (fn, ftyStx, true, dummy, dummy, dummy, dummy, none, false)
              else
                checkFactFieldType s!"{d}.{fn}" fty
                let ftyStx ← delabTyped fty
                let isRecField := mentionsClique clique fty
                let (ftT, encFn, decFn, digFn) ← mkRecCode clique encName decName digName fuelId fty
                let defTerm? ← if isStruct then
                  match Lean.getDefaultFnForField? env d fn with
                  | some defFn =>
                    match env.find? defFn with
                    | some (.defnInfo di) =>
                      -- Inline the `_default` body (`_default` itself is elaborator-only in Lean 4.36)
                      let body := di.value.beta pFVars
                      let body := if body.isAppOfArity ``id 2 then body.appArg! else body
                      -- Only inline if it does not depend on extra lambda args (other fields)
                      if body.isLambda then pure none else pure (some (← delabTyped body))
                    | _ => pure none
                  | none => pure none
                else pure none
                out := out.push (fn, ftyStx, false, ftT, encFn, decFn, digFn, defTerm?, isRecField)
            return out
          specs := specs.push (cn, tag, fieldSpecs)
        return (pBinders, typeApp, specs)

    let (ftBody, regDefsBody, depTerms, encBody, decBody, digBody) ← liftTermElabM do
      let mut depRegTerms : Array Term := #[]
      for (_, _, fSpecs) in ctorSpecs do
        for (_, fty, isP, _, _, _, _, _, isRecF) in fSpecs do
          if !isP && !isRecF then
            depRegTerms := depRegTerms.push (← `(Fact.typeDefs (α := $fty)))
      let regFn ← depRegTerms.foldlM (init := ← `(fun (m : Std.TreeMap Ontology.TypeId FactType) => m))
        fun acc f => `(fun m => $f ($acc m))

      let mkCtorCode (isS : Bool) (cn : Name) (tag : String) (fSpecs : Array (Name × Term × Bool × Term × Term × Term × Term × Option Term × Bool)) := do
        let ctorId := mkIdent cn
        let mut fts : Array Term := #[]
        let mut patVars : Array Ident := #[]
        let tagPair ← `(("$tag", Lean.Json.str $(quote tag)))
        let mut encPairs : Array Term := if isS then #[] else #[tagPair]
        let mut allowed : Array Term := if isS then #[] else #[quote "$tag"]
        let mut decStmts : Array (TSyntax `doElem) := #[]
        let mut proofGuards : Array (Ident × Term × String) := #[]
        let mut digParts : Array Term := #[]
        for (fn, fty, isP, ftT, encFn, decFn, digFn, defT?, _) in fSpecs do
          let fname := fn.getString!; let vId := mkIdent fn
          patVars := patVars.push vId
          if isP then proofGuards := proofGuards.push (vId, fty, fname)
          else
            fts := fts.push (← `({ name := $(quote fname), schema := $ftT, hasDefault := $(quote defT?.isSome) : FactFieldDef }))
            allowed := allowed.push (quote fname)
            encPairs := encPairs.push (← `(($(quote fname), $encFn $vId)))
            digParts := digParts.push (← `($digFn $vId))
            let defOpt ← match defT? with | some dt => `(some ($dt : $fty)) | none => `(none)
            decStmts := decStmts.push (← `(doElem| let $vId:ident : $fty ← decodeFieldWith $objId $(quote fname) $decFn $defOpt))
        let patTerms : Array Term := patVars.map fun v => ⟨v.raw⟩
        let pat ← `($ctorId:ident $patTerms*)
        let mut retExpr ← `(Except.ok ($ctorId:ident $patTerms*))
        for (vId, fty, fname) in proofGuards.reverse do
          retExpr ← `(if $vId:ident : $fty then $retExpr else Except.error ({ code := "fact.proof_failed", path := [$(quote fname)], detail := "decidable proof invariant failed on decode" } : DecodeError))
        let encObj ← `(Lean.Json.mkObj [$[$encPairs],*])
        let decDo ← `(do
          rejectUnknownKeys $objId #[$[$allowed],*]
          $[$decStmts:doElem]*
          ($retExpr))
        let digTag := if isS then s!"record:{tidStr}" else s!"sum:{tidStr}::{tag}"
        let digExpr ← `(Digest.tagged $(quote digTag) #[$[$digParts],*])
        return (fts, pat, encObj, decDo, digExpr)

      if isStruct && ctorSpecs.size == 1 then
        let (cn, tag, fSpecs) := ctorSpecs[0]!
        let (fts, pat, encObj, decDo, digExpr) ← mkCtorCode true cn tag fSpecs
        let ft ← `(FactType.record #[$[$fts],*])
        let eb ← `(fun _f _v => match _f with | 0 => depthExceededJson | $fuelId + 1 => match _v with | $pat => $encObj)
        let db ← `(fun _f _j => match _f with
          | 0 => .error DecodeError.maxDepthExceeded
          | $fuelId + 1 => do
            let $objId ← expectJsonObj _j
            ($decDo))
        let gb ← `(fun _f _v => match _f with | 0 => Digest.tagged "max_depth" #[] | $fuelId + 1 => match _v with | $pat => $digExpr)
        return (ft, regFn, depRegTerms, eb, db, gb)
      else
        let mut ctorFts : Array Term := #[]
        let mut encAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
        let mut decAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
        let mut digAlts : Array (TSyntax ``Lean.Parser.Term.matchAlt) := #[]
        for (cn, tag, fSpecs) in ctorSpecs do
          let (fts, pat, encObj, decDo, digExpr) ← mkCtorCode false cn tag fSpecs
          ctorFts := ctorFts.push (← `({ tag := $(quote tag), fields := #[$[$fts],*] : FactCtorDef }))
          encAlts := encAlts.push (← `(Lean.Parser.Term.matchAltExpr| | $pat => $encObj))
          decAlts := decAlts.push (← `(Lean.Parser.Term.matchAltExpr| | $(quote tag) => $decDo))
          digAlts := digAlts.push (← `(Lean.Parser.Term.matchAltExpr| | $pat => $digExpr))
        decAlts := decAlts.push (← `(Lean.Parser.Term.matchAltExpr| | other => throw { code := "fact.unknown_tag", detail := s!"unknown tag '{other}' for {$(quote tidStr)}" }))
        let ft ← `(FactType.sum #[$[$ctorFts],*])
        let eb ← `(fun _f _v => match _f with | 0 => depthExceededJson | $fuelId + 1 => match _v with $[$encAlts:matchAlt]*)
        let db ← `(fun _f _j => match _f with
          | 0 => .error DecodeError.maxDepthExceeded
          | $fuelId + 1 => do
            let $objId ← expectJsonObj _j
            let some (.str _tag) := ($objId).get? "$tag" | throw { code := "fact.missing_tag", path := ["$tag"] }
            (match _tag with $[$decAlts:matchAlt]*))
        let gb ← `(fun _f _v => match _f with | 0 => Digest.tagged "max_depth" #[] | $fuelId + 1 => match _v with $[$digAlts:matchAlt]*)
        return (ft, regFn, depRegTerms, eb, db, gb)

    allDepRegTerms := allDepRegTerms ++ depTerms
    cliqueTypeDefPairs := cliqueTypeDefPairs.push (d, tidTerm, ftBody)
    let eId := mkIdent (encName d); let dId := mkIdent (decName d); let gId := mkIdent (digName d)
    encDefs := encDefs.push (← `(def $eId:ident $paramBinders:bracketedBinder* : Nat → $typeAppTerm → Lean.Json := $encBody))
    decDefs := decDefs.push (← `(def $dId:ident $paramBinders:bracketedBinder* : Nat → Lean.Json → Except DecodeError $typeAppTerm := $decBody))
    digDefs := digDefs.push (← `(def $gId:ident $paramBinders:bracketedBinder* : Nat → $typeAppTerm → Digest := $digBody))

    if !isMut then
      let rootFt ← if isRecClique then liftTermElabM `(FactType.ref $tidTerm) else pure ftBody
      let regFull ← liftTermElabM do
        if isRecClique then cliqueTypeDefPairs.foldlM (init := regDefsBody) fun acc (_, td, ftd) => `(fun m => ($acc m).insert $td $ftd)
        else pure regDefsBody
      instCmds := instCmds.push (← `(command|
        instance $paramBinders:bracketedBinder* : Fact $typeAppTerm where
          typeId := $tidTerm
          factType := $rootFt
          typeDefs := $regFull
          encodeJson := $eId
          decodeJson := $dId
          digest := $gId))

  if isRecClique then
    elabCommand (← `(mutual $encDefs:command* end))
    elabCommand (← `(mutual $decDefs:command* end))
    elabCommand (← `(mutual $digDefs:command* end))
  else
    for c in encDefs do elabCommand c
    for c in decDefs do elabCommand c
    for c in digDefs do elabCommand c

  if isMut then
    let regFull ← liftTermElabM do
      let base ← allDepRegTerms.foldlM (init := ← `(fun (m : Std.TreeMap Ontology.TypeId FactType) => m))
        fun acc f => `(fun m => $f ($acc m))
      cliqueTypeDefPairs.foldlM (init := base) fun acc (_, td, ftd) => `(fun m => ($acc m).insert $td $ftd)
    for idx in [:clique.size] do
      let d := clique[idx]!
      let (_, tidTerm, _) := cliqueTypeDefPairs[idx]!
      let some (.inductInfo indVal) := env.find? d | continue
      if indVal.numParams == 0 then
        let eId := mkIdent (encName d); let dId := mkIdent (decName d); let gId := mkIdent (digName d)
        let dTerm : Term := ⟨(mkIdent d).raw⟩
        elabCommand (← `(command|
          instance : Fact $dTerm:term where
            typeId := $tidTerm
            factType := FactType.ref $tidTerm
            typeDefs := $regFull
            encodeJson := $eId
            decodeJson := $dId
            digest := $gId))
  else
    for ic in instCmds do elabCommand ic
  return true

initialize registerDerivingHandler ``Fact mkFactDerivingHandler

end LeanDb
