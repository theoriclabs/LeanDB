import Lean.Data.Json
import LeanDb.Table
import LeanDb.Postgres.Error
import LeanDb.Postgres.Crypto
import LeanDb.Postgres.Wire

namespace LeanDb.Postgres

/-! # PostgreSQL OIDs, parameters, decoded values, and row codecs

Provides `Oid`, `PgParam`, `PgValue`, `PgRow`, `ToPgParam`, and `FromPgValue`
for `Int64`, `Int`, `Nat`, `Bool`, `String`, `Float`, `ByteArray` (`BYTEA` hex),
`Lean.Json` (`JSONB`), `Option`, and `LeanDb.Data.ColVal`.

Deliberately independent of `LeanOntology` (and never provides `ToPgParam` for
`Ontology.Password`).
-/

-- Standard PostgreSQL built-in type OIDs (`pg_type.dat`).
namespace Oid
def unspecified : UInt32 := 0
def bool : UInt32 := 16
def bytea : UInt32 := 17
def int8 : UInt32 := 20
def int2 : UInt32 := 21
def int4 : UInt32 := 23
def text : UInt32 := 25
def oid : UInt32 := 26
def json : UInt32 := 114
def float4 : UInt32 := 700
def float8 : UInt32 := 701
def bpchar : UInt32 := 1042
def varchar : UInt32 := 1043
def numeric : UInt32 := 1700
def uuid : UInt32 := 2950
def jsonb : UInt32 := 3802
end Oid

/-- A bound parameter value for Extended Query (`Bind`). Text wire format. -/
structure PgParam where
  oid : UInt32 := Oid.unspecified
  value : Option ByteArray
  deriving BEq, Inhabited

instance : Repr PgParam where
  reprPrec p _ :=
    match p.value with
    | none => f!"PgParam.null (oid={p.oid})"
    | some bs => f!"PgParam.mk (oid={p.oid}, {bs.size} bytes)"

/-- A single column value returned by PostgreSQL (`DataRow` + `FieldDesc.typeOid`). -/
structure PgValue where
  oid : UInt32 := Oid.unspecified
  raw : Option ByteArray
  deriving BEq, Inhabited

instance : Repr PgValue where
  reprPrec v _ :=
    match v.raw with
    | none => f!"PgValue.null (oid={v.oid})"
    | some bs => f!"PgValue.mk (oid={v.oid}, {bs.size} bytes)"

def PgValue.isNull (v : PgValue) : Bool :=
  v.raw.isNone

def PgValue.asText? (v : PgValue) : Except String (Option String) :=
  match v.raw with
  | none => .ok none
  | some bs =>
      match String.fromUTF8? bs with
      | some s => .ok (some s)
      | none => .error "invalid UTF-8 bytes in PostgreSQL text value"

def PgValue.requireText (v : PgValue) (expected : String) : Except String String := do
  match ← v.asText? with
  | none => throw s!"unexpected NULL while decoding {expected}"
  | some s => return s

-- ============================================================================
-- BYTEA hex & escape decoding
-- ============================================================================

/-- Decode PostgreSQL `BYTEA` text format (both `\x<hex>` and legacy escape). -/
def decodePgBytea (raw : String) : Except String ByteArray := do
  if raw.startsWith "\\x" || raw.startsWith "\\X" then
    Crypto.fromHex (raw.drop 2).toString
  else
    -- Legacy escape format fallback (`\\` and `\ooo` octal).
    let bytes := raw.toUTF8
    let mut out := ByteArray.emptyWithCapacity bytes.size
    let mut i := 0
    while i < bytes.size do
      let b := bytes.get! i
      if b == 92 then -- '\\'
        if i + 1 >= bytes.size then throw "truncated escape in bytea"
        let b1 := bytes.get! (i + 1)
        if b1 == 92 then
          out := out.push 92
          i := i + 2
        else if i + 3 < bytes.size then
          let b2 := bytes.get! (i + 2)
          let b3 := bytes.get! (i + 3)
          if 48 ≤ b1 && b1 ≤ 55 && 48 ≤ b2 && b2 ≤ 55 && 48 ≤ b3 && b3 ≤ 55 then
            let v : Nat := (b1.toNat - 48) * 64 + (b2.toNat - 48) * 8 + (b3.toNat - 48)
            out := out.push v.toUInt8
            i := i + 4
          else
            throw s!"invalid octal escape in bytea at offset {i}"
        else
          throw s!"invalid escape in bytea at offset {i}"
      else
        out := out.push b
        i := i + 1
    return out

-- ============================================================================
-- PgParam smart constructors
-- ============================================================================

def PgParam.null : PgParam := { oid := Oid.unspecified, value := none }

def PgParam.int64 (v : Int64) : PgParam :=
  { oid := Oid.int8, value := some (toString v).toUTF8 }

def PgParam.int (v : Int) : PgParam :=
  let oid :=
    if Int64.minValue.toInt ≤ v && v ≤ Int64.maxValue.toInt then Oid.int8
    else Oid.unspecified
  { oid, value := some (toString v).toUTF8 }

def PgParam.nat (v : Nat) : PgParam :=
  let oid := if v ≤ Int64.maxValue.toNatClampNeg then Oid.int8 else Oid.unspecified
  { oid, value := some (toString v).toUTF8 }

def PgParam.bool (v : Bool) : PgParam :=
  { oid := Oid.bool, value := some (if v then "t" else "f").toUTF8 }

/-- Text parameter using `Oid.unspecified` (0) so PostgreSQL infers `TEXT`,
    `VARCHAR`, `JSON`, `JSONB`, `UUID`, etc. seamlessly from column/SQL context. -/
def PgParam.text (v : String) : PgParam :=
  { oid := Oid.unspecified, value := some v.toUTF8 }

def PgParam.bytea (v : ByteArray) : PgParam :=
  { oid := Oid.bytea, value := some ("\\x" ++ Crypto.toHex v).toUTF8 }

-- ============================================================================
-- Typeclasses: ToPgParam & FromPgValue
-- ============================================================================

class ToPgParam (α : Type) where
  toPgParam : α → PgParam

class FromPgValue (α : Type) where
  fromPgValue : PgValue → Except String α

instance : ToPgParam PgParam := ⟨id⟩
instance : FromPgValue PgValue := ⟨.ok⟩

instance : ToPgParam Int64 := ⟨PgParam.int64⟩
instance : FromPgValue Int64 where
  fromPgValue v := do
    let s ← v.requireText "Int64"
    let some i := s.trimAscii.toString.toInt?
      | throw s!"expected Int64, got {String.quote s}"
    if i < Int64.minValue.toInt || i > Int64.maxValue.toInt then
      throw s!"integer {i} out of Int64 range"
    return Int64.ofInt i

instance : ToPgParam Int := ⟨PgParam.int⟩
instance : FromPgValue Int where
  fromPgValue v := do
    let s ← v.requireText "Int"
    let some i := s.trimAscii.toString.toInt?
      | throw s!"expected Int, got {String.quote s}"
    return i

instance : ToPgParam Nat := ⟨PgParam.nat⟩
instance : FromPgValue Nat where
  fromPgValue v := do
    let s ← v.requireText "Nat"
    let some n := s.trimAscii.toString.toNat?
      | throw s!"expected non-negative Nat, got {String.quote s}"
    return n

instance : ToPgParam Bool := ⟨PgParam.bool⟩
instance : FromPgValue Bool where
  fromPgValue v := do
    let s := (← v.requireText "Bool").trimAscii.toString
    if v.oid == Oid.int2 || v.oid == Oid.int4 || v.oid == Oid.int8 then
      match s with
      | "1" => return true
      | "0" => return false
      | _ => throw s!"expected 0/1 boolean integer, got {String.quote s}"
    else
      match s.toLower with
      | "t" | "true" => return true
      | "f" | "false" => return false
      | _ => throw s!"expected boolean ('t'/'f'), got {String.quote s}"

instance : ToPgParam String := ⟨PgParam.text⟩
instance : FromPgValue String where
  fromPgValue v := v.requireText "String"

instance : ToPgParam ByteArray := ⟨PgParam.bytea⟩
instance : FromPgValue ByteArray where
  fromPgValue v := do
    let s ← v.requireText "ByteArray"
    decodePgBytea s

instance : ToPgParam LeanDb.SqlAtom where
  toPgParam
    | .int64 v => PgParam.int64 v
    | .text v => PgParam.text v
    | .blob bs => PgParam.bytea bs
    | .null => PgParam.null

instance : FromPgValue LeanDb.SqlAtom where
  fromPgValue v :=
    if v.isNull then .ok .null
    else if v.oid == Oid.int2 || v.oid == Oid.int4 || v.oid == Oid.int8 || v.oid == Oid.oid then
      .int64 <$> FromPgValue.fromPgValue v
    else if v.oid == Oid.bool then
      (fun (b : Bool) => .int64 (if b then 1 else 0)) <$> FromPgValue.fromPgValue v
    else if v.oid == Oid.bytea then
      .blob <$> FromPgValue.fromPgValue v
    else
      .text <$> FromPgValue.fromPgValue v

-- ============================================================================
-- Rows
-- ============================================================================

/-- One decoded row returned by a PostgreSQL query, pairing column metadata
    with raw wire values. -/
structure PgRow where
  fields : Array FieldDesc
  values : Array PgValue
  deriving Repr

def PgRow.size (row : PgRow) : Nat :=
  row.values.size

def PgRow.get? (row : PgRow) (idx : Nat) : Option PgValue :=
  row.values[idx]?

def PgRow.columnName (row : PgRow) (idx : Nat) : String :=
  (row.fields[idx]?.map (·.name)).getD s!"column[{idx}]"

def PgRow.getAs [FromPgValue α] (row : PgRow) (idx : Nat) : Except PgError α := do
  let some v := row.values[idx]?
    | throw (.decode (row.columnName idx) s!"column index {idx} out of bounds (row has {row.values.size} columns)")
  match FromPgValue.fromPgValue v with
  | .ok a => return a
  | .error msg => throw (.decode (row.columnName idx) msg)

def PgRow.findIndex? (row : PgRow) (name : String) : Option Nat :=
  row.fields.findIdx? (fun f => f.name == name)

def PgRow.getByName? (row : PgRow) (name : String) : Option PgValue :=
  row.findIndex? name >>= fun idx => row.values[idx]?

def PgRow.getByNameAs [FromPgValue α] (row : PgRow) (name : String) : Except PgError α := do
  let some idx := row.findIndex? name
    | throw (.decode name s!"column {String.quote name} not found in result set")
  row.getAs idx

/-- Convert every column in `row` into a `LeanDb.SqlAtom` using PostgreSQL OIDs. -/
def PgRow.toSqlAtoms (row : PgRow) : Except PgError (Array LeanDb.SqlAtom) := do
  let mut out : Array LeanDb.SqlAtom := Array.mkEmpty row.values.size
  for i in [:row.values.size] do
    out := out.push (← row.getAs (α := LeanDb.SqlAtom) i)
  return out

end LeanDb.Postgres
