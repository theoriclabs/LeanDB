import Lean.Data.Json
import LeanDb.Core
import LeanDb.Postgres.Error
import LeanDb.Postgres.Crypto
import LeanDb.Postgres.Wire

namespace LeanDb.Postgres

/-! # PostgreSQL OIDs, parameters, decoded values, and row codecs

Provides `Oid`, `PgParam`, `PgValue`, `PgRow`, `ToPgParam`, and `FromPgValue`
for `Int64`, `Int`, `Nat`, `Bool`, `String`, `Float`, `ByteArray` (`BYTEA` hex),
`Lean.Json` (canonical `(toJson a).compress` text parity + `JSONB`), `Option`,
and `LeanDb.Col`.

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
-- Exact Float text encoding & parsing
-- ============================================================================

/-- Encode a `Float` in PostgreSQL text format, preserving exact IEEE-754 bits
    for finite values via `LeanDb.renderRealExact`. -/
def formatPgFloat (v : Float) : String :=
  if v.isNaN then "NaN"
  else if v.isInf then if v < 0.0 then "-Infinity" else "Infinity"
  else
    match LeanDb.renderRealExact v with
    | .ok s => s
    | .error _ => toString v

/-- Parse a PostgreSQL `float4`/`float8` text literal (including scientific
    notation with positive/negative exponents, `-0`, `NaN`, `Infinity`, `-Infinity`). -/
def parsePgFloat (raw : String) : Except String Float := do
  let s := raw.trimAscii.toString
  if s.isEmpty then throw "empty float literal"
  let lower := s.toLower
  if lower == "nan" then return (0.0 : Float) / 0.0
  if lower == "infinity" || lower == "+infinity" || lower == "inf" || lower == "+inf" then
    return (1.0 : Float) / 0.0
  if lower == "-infinity" || lower == "-inf" then
    return (-1.0 : Float) / 0.0
  let chars := s.toList
  let (neg, chars) :=
    match chars with
    | '-' :: rest => (true, rest)
    | '+' :: rest => (false, rest)
    | _ => (false, chars)
  if chars.isEmpty then throw s!"invalid float literal: {raw}"
  let mut mantissa : Nat := 0
  let mut fracDigits : Nat := 0
  let mut seenDot := false
  let mut seenDigit := false
  let mut rest := chars
  while !rest.isEmpty do
    match rest with
    | c :: tl =>
        if '0' ≤ c && c ≤ '9' then
          seenDigit := true
          mantissa := mantissa * 10 + (c.toNat - '0'.toNat)
          if seenDot then fracDigits := fracDigits + 1
          rest := tl
        else if c == '.' && !seenDot then
          seenDot := true
          rest := tl
        else if c == 'e' || c == 'E' then
          break
        else
          throw s!"invalid character '{c}' in float literal: {raw}"
    | [] => break
  if !seenDigit then throw s!"no digits in float literal: {raw}"
  let mut expVal : Int := 0
  match rest with
  | [] => pure ()
  | c :: tl =>
      if c != 'e' && c != 'E' then
        throw s!"unexpected trailing characters in float literal: {raw}"
      let (expNeg, expChars) :=
        match tl with
        | '-' :: r => (true, r)
        | '+' :: r => (false, r)
        | r => (false, r)
      if expChars.isEmpty then throw s!"missing exponent in float literal: {raw}"
      let mut expNat : Nat := 0
      for ec in expChars do
        if '0' ≤ ec && ec ≤ '9' then
          expNat := expNat * 10 + (ec.toNat - '0'.toNat)
        else
          throw s!"invalid exponent character '{ec}' in float literal: {raw}"
      expVal := if expNeg then -(Int.ofNat expNat) else Int.ofNat expNat
  let totalExp : Int := expVal - Int.ofNat fracDigits
  let mag : Float :=
    if totalExp < 0 then
      Float.ofScientific mantissa true (-totalExp).toNat
    else
      Float.ofScientific mantissa false totalExp.toNat
  return if neg then -mag else mag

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

def PgParam.float (v : Float) : PgParam :=
  { oid := Oid.float8, value := some (formatPgFloat v).toUTF8 }

def PgParam.bytea (v : ByteArray) : PgParam :=
  { oid := Oid.bytea, value := some ("\\x" ++ Crypto.toHex v).toUTF8 }

/-- Canonical compressed JSON (`v.compress`, byte-identical to `LeanDb/Json.lean`).
    Uses `Oid.unspecified` so it binds cleanly to `TEXT COLLATE "C"`, `JSON`, or `JSONB`. -/
def PgParam.json (v : Lean.Json) : PgParam :=
  { oid := Oid.unspecified, value := some v.compress.toUTF8 }

/-- Explicit `JSONB`-typed parameter for `JSONB` expressions without column context. -/
def PgParam.jsonb (v : Lean.Json) : PgParam :=
  { oid := Oid.jsonb, value := some v.compress.toUTF8 }

/-- Encode any `Lean.ToJson` value as canonical compressed JSON text. -/
def PgParam.canonicalJson [Lean.ToJson α] (a : α) : PgParam :=
  PgParam.json (Lean.toJson a)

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

instance : ToPgParam Float := ⟨PgParam.float⟩
instance : FromPgValue Float where
  fromPgValue v := do
    let s ← v.requireText "Float"
    parsePgFloat s

instance : ToPgParam ByteArray := ⟨PgParam.bytea⟩
instance : FromPgValue ByteArray where
  fromPgValue v := do
    let s ← v.requireText "ByteArray"
    decodePgBytea s

instance : ToPgParam Lean.Json := ⟨PgParam.json⟩
instance : FromPgValue Lean.Json where
  fromPgValue v := do
    let s ← v.requireText "Json"
    Lean.Json.parse s

instance [ToPgParam α] : ToPgParam (Option α) where
  toPgParam
    | none => PgParam.null
    | some a => ToPgParam.toPgParam a

instance [FromPgValue α] : FromPgValue (Option α) where
  fromPgValue v :=
    if v.isNull then .ok none
    else some <$> FromPgValue.fromPgValue v

instance : ToPgParam LeanDb.Col where
  toPgParam
    | .int v => PgParam.int64 v
    | .text v => PgParam.text v
    | .real v => PgParam.float v
    | .null => PgParam.null

instance : FromPgValue LeanDb.Col where
  fromPgValue v :=
    if v.isNull then .ok .null
    else if v.oid == Oid.int2 || v.oid == Oid.int4 || v.oid == Oid.int8 || v.oid == Oid.oid then
      .int <$> FromPgValue.fromPgValue v
    else if v.oid == Oid.bool then
      (fun (b : Bool) => .int (if b then 1 else 0)) <$> FromPgValue.fromPgValue v
    else if v.oid == Oid.float4 || v.oid == Oid.float8 then
      .real <$> FromPgValue.fromPgValue v
    else
      .text <$> FromPgValue.fromPgValue v

/-- Decode a `PgValue` into a `LeanDb.Col` guided by a known `LeanDb.SqlType`. -/
def PgValue.toColFor (sqlType : LeanDb.SqlType) (v : PgValue) : Except String LeanDb.Col :=
  if v.isNull then .ok .null
  else match sqlType with
    | .integer =>
        if v.oid == Oid.bool then
          (fun (b : Bool) => .int (if b then 1 else 0)) <$> FromPgValue.fromPgValue v
        else
          .int <$> FromPgValue.fromPgValue v
    | .text => .text <$> FromPgValue.fromPgValue v
    | .real => .real <$> FromPgValue.fromPgValue v

/-- Decode a canonical JSON value via `Lean.FromJson`. -/
def PgValue.parseCanonicalJson [Lean.FromJson α] (v : PgValue) : Except String α := do
  let j : Lean.Json ← FromPgValue.fromPgValue v
  Lean.fromJson? j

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

/-- Convert every column in `row` into a `LeanDb.Col` using PostgreSQL OIDs. -/
def PgRow.toCols (row : PgRow) : Except PgError (Array LeanDb.Col) := do
  let mut out : Array LeanDb.Col := Array.mkEmpty row.values.size
  for i in [:row.values.size] do
    out := out.push (← row.getAs (α := LeanDb.Col) i)
  return out

/-- Convert every column in `row` into a `LeanDb.Col` guided by expected `SqlType`s. -/
def PgRow.toColsFor (row : PgRow) (types : Array LeanDb.SqlType) : Except PgError (Array LeanDb.Col) := do
  if row.values.size != types.size then
    throw (.decode "" s!"expected {types.size} columns, got {row.values.size}")
  let mut out : Array LeanDb.Col := Array.mkEmpty types.size
  for i in [:types.size] do
    match row.values[i]!.toColFor types[i]! with
    | .ok c => out := out.push c
    | .error msg => throw (.decode (row.columnName i) msg)
  return out

end LeanDb.Postgres
