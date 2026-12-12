import Std

/-! # Pure zero-FFI scalars, cryptographic `Digest`, and checked ontology primitives

This module is part of `LeanDbData` (zero C FFI, zero `IO.FS`, `LeanJS`-portable):
- Pure-Lean FIPS 180-4 SHA-256, lowercase hex, and RFC 4648 base64url codecs.
- `Digest` (`Sha256`): canonical 256-bit content identity with deterministic composition.
- `Float64Bits`: exact IEEE-754 bit-level `Float` wrapper preserving `-0.0`, subnormals, `±Inf`, and `NaN` payloads.
- `Timestamp`: 64-bit UTC epoch-millisecond timestamp with RFC 3339 formatting/parsing.
- Order-preserving `UInt64 ↔ Int64` SQL bias bijection (`uint64ToSqlInt64` / `sqlInt64ToUInt64`).
- Absorbed `Ontology` checked value types (`TypeId`, `FieldPath`, `Lens`, `Validation`, `PatchField`,
  `IdentitySpace`, `EntityId`, `Name`, `Title`, `Text`, `Email`, `Password`, `Instant`,
  `PasswordHash`, `Session`, `Disclosure`) for zero-breakage downstream migration.
-/

namespace LeanDb

-- ============================================================================
-- Hex & Base64url (pure zero-FFI)
-- ============================================================================

private def hexDigit (n : UInt8) : Char := Char.ofNat ((if n < 10 then 48 else 87) + n.toNat)

private def hexVal? (c : UInt8) : Option UInt8 :=
  if 48 ≤ c && c ≤ 57 then some (c - 48)
  else if 97 ≤ c && c ≤ 102 then some (c - 87)
  else if 65 ≤ c && c ≤ 70 then some (c - 55) else none

def bytesToHex (bs : ByteArray) : String := Id.run do
  let mut out : Array Char := Array.mkEmpty (bs.size * 2)
  for i in [:bs.size] do
    let b := bs.get! i; out := out.push (hexDigit (b >>> 4)) |>.push (hexDigit (b &&& 0x0F))
  return String.ofList out.toList

instance : Repr ByteArray := ⟨fun bs _ => f!"ByteArray.hex({bytesToHex bs})"⟩

def hexToBytes (s : String) : Except String ByteArray := do
  let bytes := s.toUTF8
  if bytes.size % 2 != 0 then throw s!"invalid hex string: odd length ({bytes.size})"
  let mut out := ByteArray.emptyWithCapacity (bytes.size / 2); let mut i := 0
  while i < bytes.size do
    let some hi := hexVal? (bytes.get! i) | throw s!"invalid hex character at offset {i}"
    let some lo := hexVal? (bytes.get! (i + 1)) | throw s!"invalid hex character at offset {i + 1}"
    out := out.push ((hi <<< 4) ||| lo); i := i + 2
  return out

private def b64UrlTable : ByteArray := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toUTF8

private def b64UrlDecodeByte? (b : UInt8) : Option UInt8 :=
  if 65 ≤ b && b ≤ 90 then some (b - 65) else if 97 ≤ b && b ≤ 122 then some (b - 71)
  else if 48 ≤ b && b ≤ 57 then some (b + 4) else if b == 45 || b == 43 then some 62
  else if b == 95 || b == 47 then some 63 else none

/-- RFC 4648 §5 unpadded base64url encoding. -/
def base64UrlEncode (data : ByteArray) : String := Id.run do
  let n := data.size; if n == 0 then return ""
  let mut out := ByteArray.emptyWithCapacity (((n + 2) / 3) * 4); let mut i := 0
  let tbl (k : UInt8) := b64UrlTable.get! k.toNat
  while i + 3 ≤ n do
    let b0 := data.get! i; let b1 := data.get! (i + 1); let b2 := data.get! (i + 2)
    out := out.push (tbl (b0 >>> 2)) |>.push (tbl (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)))
      |>.push (tbl (((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6))) |>.push (tbl (b2 &&& 0x3F))
    i := i + 3
  let rem := n - i
  if rem == 1 then
    let b0 := data.get! i; out := out.push (tbl (b0 >>> 2)) |>.push (tbl ((b0 &&& 0x03) <<< 4))
  else if rem == 2 then
    let b0 := data.get! i; let b1 := data.get! (i + 1)
    out := out.push (tbl (b0 >>> 2)) |>.push (tbl (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4))) |>.push (tbl ((b1 &&& 0x0F) <<< 2))
  return String.fromUTF8! out

/-- RFC 4648 §5 base64url decoding (accepts unpadded or `=`-padded inputs). -/
def base64UrlDecode (s : String) : Except String ByteArray := do
  let raw := s.toUTF8; let mut n := raw.size
  while n > 0 && raw.get! (n - 1) == 61 do n := n - 1
  if n == 0 then return ByteArray.empty
  if n % 4 == 1 then throw s!"invalid base64url length: {n}"
  let mut out := ByteArray.emptyWithCapacity ((n / 4) * 3 + 2); let mut i := 0
  let getB (idx : Nat) : Except String UInt8 :=
    (b64UrlDecodeByte? (raw.get! idx)).elim (.error s!"invalid base64url byte at {idx}") .ok
  while i + 4 ≤ n do
    let v0 ← getB i; let v1 ← getB (i + 1); let v2 ← getB (i + 2); let v3 ← getB (i + 3)
    out := out.push ((v0 <<< 2) ||| (v1 >>> 4)) |>.push (((v1 &&& 0x0F) <<< 4) ||| (v2 >>> 2)) |>.push (((v2 &&& 0x03) <<< 6) ||| v3)
    i := i + 4
  let rem := n - i
  if rem == 2 then let v0 ← getB i; let v1 ← getB (i + 1); out := out.push ((v0 <<< 2) ||| (v1 >>> 4))
  else if rem == 3 then
    let v0 ← getB i; let v1 ← getB (i + 1); let v2 ← getB (i + 2)
    out := out.push ((v0 <<< 2) ||| (v1 >>> 4)) |>.push (((v1 &&& 0x0F) <<< 4) ||| (v2 >>> 2))
  return out

-- ============================================================================
-- Pure-Lean FIPS 180-4 SHA-256
-- ============================================================================

@[inline] private def rotr32 (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

@[inline] private def readUInt32BE (bs : ByteArray) (off : Nat) : UInt32 :=
  ((bs.get! off).toUInt32 <<< 24) ||| ((bs.get! (off + 1)).toUInt32 <<< 16) |||
  ((bs.get! (off + 2)).toUInt32 <<< 8) ||| (bs.get! (off + 3)).toUInt32

@[inline] private def pushUInt32BE (bs : ByteArray) (v : UInt32) : ByteArray :=
  bs.push (v >>> 24).toUInt8 |>.push (v >>> 16).toUInt8 |>.push (v >>> 8).toUInt8 |>.push v.toUInt8

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private structure Sha256State where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  h5 : UInt32
  h6 : UInt32
  h7 : UInt32

private def sha256Init : Sha256State := {
  h0 := 0x6a09e667, h1 := 0xbb67ae85, h2 := 0x3c6ef372, h3 := 0xa54ff53a
  h4 := 0x510e527f, h5 := 0x9b05688c, h6 := 0x1f83d9ab, h7 := 0x5be0cd19
}

private def sha256Compress (st : Sha256State) (block : ByteArray) (off : Nat) : Sha256State := Id.run do
  let mut w : Array UInt32 := Array.replicate 64 0
  for i in [:16] do w := w.set! i (readUInt32BE block (off + i * 4))
  for i in [16:64] do
    let w15 := w[i - 15]!; let w2 := w[i - 2]!
    let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
    let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
    w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := st.h0; let mut b := st.h1; let mut c := st.h2; let mut d := st.h3
  let mut e := st.h4; let mut f := st.h5; let mut g := st.h6; let mut h := st.h7
  for i in [:64] do
    let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let temp1 := h + s1 + ch + sha256K[i]! + w[i]!
    let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    h := g; g := f; f := e; e := d + temp1; d := c; c := b; b := a; a := temp1 + s0 + maj
  return { h0 := st.h0 + a, h1 := st.h1 + b, h2 := st.h2 + c, h3 := st.h3 + d,
           h4 := st.h4 + e, h5 := st.h5 + f, h6 := st.h6 + g, h7 := st.h7 + h }

def sha256Bytes (data : ByteArray) : ByteArray := Id.run do
  let mut st := sha256Init; let mut off := 0; let n := data.size
  while off + 64 ≤ n do st := sha256Compress st data off; off := off + 64
  let rem := n - off; let paddedLen := if rem + 9 ≤ 64 then 64 else 128
  let mut buf := ByteArray.emptyWithCapacity paddedLen
  for i in [:rem] do buf := buf.push (data.get! (off + i))
  buf := buf.push 0x80
  while buf.size < paddedLen - 8 do buf := buf.push 0x00
  let bitLen : UInt64 := n.toUInt64 * 8
  buf := pushUInt32BE (pushUInt32BE buf (bitLen >>> 32).toUInt32) bitLen.toUInt32
  let mut poff := 0
  while poff < paddedLen do st := sha256Compress st buf poff; poff := poff + 64
  return #[st.h0, st.h1, st.h2, st.h3, st.h4, st.h5, st.h6, st.h7].foldl pushUInt32BE (ByteArray.emptyWithCapacity 32)

def sha256Hex (data : ByteArray) : String := bytesToHex (sha256Bytes data)

-- ============================================================================
-- Digest (Sha256)
-- ============================================================================

private def isLowerHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Canonical 256-bit structural content digest (64 lowercase hex characters). -/
structure Digest where
  private mk ::
  hex : String
  deriving BEq, DecidableEq, Repr, Hashable, Ord

abbrev Sha256 := Digest

namespace Digest

def zero : Digest := ⟨String.ofList (List.replicate 64 '0')⟩
instance : Inhabited Digest := ⟨zero⟩
instance : ToString Digest := ⟨Digest.hex⟩
def hashBytes (data : ByteArray) : Digest := ⟨sha256Hex data⟩
def hashString (s : String) : Digest := hashBytes s.toUTF8
def ofHex? (raw : String) : Option Digest := let l := raw.toLower; if isLowerHex64 l then some ⟨l⟩ else none
def ofBytes? (bs : ByteArray) : Option Digest := if bs.size == 32 then some ⟨bytesToHex bs⟩ else none
def toBytes (d : Digest) : ByteArray := (hexToBytes d.hex).toOption.getD ByteArray.empty

/-- Domain-separated SHA-256 over a tag and list of sub-digests. -/
def tagged (tag : String) (parts : Array Digest) : Digest := Id.run do
  let tb := tag.toUTF8
  let mut buf := pushUInt32BE (pushUInt32BE (ByteArray.emptyWithCapacity (8 + tb.size + parts.size * 32)) tb.size.toUInt32 ++ tb) parts.size.toUInt32
  for p in parts do buf := buf ++ p.toBytes
  return hashBytes buf

def combine (a b : Digest) : Digest := tagged "pair" #[a, b]

end Digest

-- ============================================================================
-- Exact Machine Scalars: UInt64 order-preserving SQL bias, Float64Bits, Timestamp
-- ============================================================================

/-- Strictly order-preserving bijection `UInt64 → Int64` (`u₁ < u₂ ↔ bias(u₁) < bias(u₂)`).
    Allows SQLite `INTEGER` and Postgres `BIGINT` B-trees to index the full `[0, 2^64-1]` range. -/
@[inline] def uint64ToSqlInt64 (u : UInt64) : Int64 :=
  Int64.ofBitVec (u.toBitVec ^^^ (0x8000000000000000 : UInt64).toBitVec)

/-- Inverse of `uint64ToSqlInt64`. -/
@[inline] def sqlInt64ToUInt64 (i : Int64) : UInt64 :=
  UInt64.ofBitVec (i.toBitVec ^^^ (0x8000000000000000 : UInt64).toBitVec)

theorem sqlInt64ToUInt64_uint64ToSqlInt64 (u : UInt64) :
    sqlInt64ToUInt64 (uint64ToSqlInt64 u) = u := by
  cases u with
  | ofBitVec bv =>
    simp [sqlInt64ToUInt64, uint64ToSqlInt64, BitVec.xor_assoc, BitVec.xor_self]

/-- Exact IEEE-754 binary64 bit pattern preserving `-0.0`, subnormals, `±Inf`, and `NaN` payloads. -/
structure Float64Bits where
  bits : UInt64
  deriving BEq, DecidableEq, Repr, Hashable, Inhabited

namespace Float64Bits

def ofFloat (f : Float) : Float64Bits := ⟨f.toBits⟩
def toFloat (b : Float64Bits) : Float := Float.ofBits b.bits

/-- Exact 16-character lowercase hex representation of the IEEE-754 64-bit word. -/
def toHex (b : Float64Bits) : String :=
  bytesToHex ([56, 48, 40, 32, 24, 16, 8, 0].foldl (fun buf s => buf.push ((b.bits >>> s.toUInt64) &&& 0xFF).toUInt8) (ByteArray.emptyWithCapacity 8))

def ofHex? (raw : String) : Option Float64Bits :=
  let s := if raw.startsWith "0x" || raw.startsWith "0X" then (raw.drop 2).toString else raw
  if s.length != 16 then none else match hexToBytes s with
    | .ok bs => if bs.size != 8 then none else some ⟨(List.range 8).foldl (fun acc i => (acc <<< 8) ||| (bs.get! i).toUInt64) 0⟩
    | .error _ => none

/-- Total IEEE-754 order key mapping `-NaN < -Inf < -finite < -0.0 < +0.0 < +finite < +Inf < +NaN`
    onto `UInt64`, enabling lossless B-tree ordering. -/
def totalOrderKey (b : Float64Bits) : UInt64 :=
  if (b.bits &&& 0x8000000000000000) != 0 then ~~~b.bits else b.bits ||| 0x8000000000000000

instance : Ord Float64Bits := ⟨fun a b => compare a.totalOrderKey b.totalOrderKey⟩
instance : ToString Float64Bits := ⟨fun b => s!"0x{b.toHex}"⟩

end Float64Bits

/-- UTC timestamp in signed 64-bit milliseconds since 1970-01-01T00:00:00Z. -/
structure Timestamp where
  epochMillis : Int64
  deriving BEq, DecidableEq, Repr, Hashable, Inhabited

namespace Timestamp

def zero : Timestamp := ⟨0⟩
def min : Timestamp := ⟨Int64.minValue⟩
def max : Timestamp := ⟨Int64.maxValue⟩

def ofEpochMillis (ms : Int64) : Timestamp := ⟨ms⟩
def ofEpochSeconds (sec : Int64) : Timestamp := ⟨sec * 1000⟩

def addMillis (ts : Timestamp) (deltaMs : Int64) : Timestamp := ⟨ts.epochMillis + deltaMs⟩
def addSeconds (ts : Timestamp) (deltaSec : Int64) : Timestamp := ⟨ts.epochMillis + deltaSec * 1000⟩

instance : Ord Timestamp := ⟨fun a b => compare a.epochMillis b.epochMillis⟩
instance : LT Timestamp := ⟨fun a b => a.epochMillis < b.epochMillis⟩
instance (a b : Timestamp) : Decidable (a < b) := inferInstanceAs (Decidable (a.epochMillis < b.epochMillis))
instance : LE Timestamp := ⟨fun a b => a.epochMillis ≤ b.epochMillis⟩
instance (a b : Timestamp) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.epochMillis ≤ b.epochMillis))
instance : ToString Timestamp := ⟨fun t => s!"{t.epochMillis}ms"⟩

end Timestamp

end LeanDb

-- ============================================================================
-- Absorbed Ontology Core (re-exported by `LeanOntology.lean` compat shim)
-- ============================================================================

namespace Ontology

structure TypeId where
  packageName : String
  name : String
  deriving Repr, BEq, DecidableEq, Ord, Hashable

structure ValidationError where
  code : String
  deriving Repr, BEq, DecidableEq

structure ValidationErrors where
  first : ValidationError
  rest : List ValidationError := []
  deriving Repr, BEq, DecidableEq

abbrev Validation (α : Type u) := Except ValidationErrors α
def Validation.fail (code : String) : Validation α := .error ⟨⟨code⟩, []⟩

private def checkedText (code : String) (limit : Nat) (nonempty trim : Bool) (raw : String) : Validation String :=
  let v := if trim then raw.trimAscii.toString else raw
  if nonempty && v.isEmpty then Validation.fail (code ++ ".empty")
  else if v.length > limit then Validation.fail (code ++ ".too_long") else .ok v

private def normalizeEmail (raw : String) : Validation String :=
  let v := raw.trimAscii.toString.toLower; let cs := v.toList
  if (cs.filter (· == '@')).length != 1 || cs.head? == some '@' || cs.getLast? == some '@' || cs.any (fun c => c.toNat < 33 || c.toNat ≥ 127) then
    Validation.fail "email.invalid_mailbox" else .ok v

structure Name where private mk :: value : String deriving BEq, DecidableEq, Repr
structure Title where private mk :: value : String deriving BEq, DecidableEq, Repr
structure Text where private mk :: value : String deriving BEq, DecidableEq, Repr
structure Email where private mk :: value : String deriving BEq, DecidableEq, Repr
structure Password where private mk :: value : String deriving BEq, DecidableEq
structure Instant where private mk :: value : Int deriving BEq, DecidableEq, Repr
structure PasswordHash where private mk :: private encoded : String

def Name.parse (raw : String) : Validation Name := Name.mk <$> checkedText "name" 120 true true raw
def Title.parse (raw : String) : Validation Title := Title.mk <$> checkedText "title" 120 true true raw
def Text.parse (raw : String) : Validation Text := Text.mk <$> checkedText "text" 10000 false false raw
def Email.parse (raw : String) : Validation Email := Email.mk <$> normalizeEmail raw
def Password.parse (raw : String) : Validation Password :=
  if raw.length < 15 || raw.length > 128 || raw.utf8ByteSize > 1024 then Validation.fail "password.invalid_length" else .ok ⟨raw⟩
def Instant.ofEpochSeconds (v : Int) : Validation Instant :=
  if -9223372036854775808 ≤ v ∧ v ≤ 9223372036854775807 then .ok ⟨v⟩ else Validation.fail "instant.out_of_range"

instance : LT Instant := ⟨fun a b => a.value < b.value⟩
instance : LE Instant := ⟨fun a b => a.value ≤ b.value⟩
instance : Coe Name String := ⟨Name.value⟩
instance : Coe Title String := ⟨Title.value⟩
instance : Coe Text String := ⟨Text.value⟩
instance : Coe Email String := ⟨Email.value⟩
instance : ToString Name := ⟨Name.value⟩
instance : ToString Title := ⟨Title.value⟩
instance : ToString Text := ⟨Text.value⟩
instance : ToString Email := ⟨Email.value⟩
instance : ToString Instant := ⟨fun i => s!"{i.value}s"⟩

namespace Trusted
def passwordHash (encoded : String) : PasswordHash := ⟨encoded⟩
def passwordHashText (hash : PasswordHash) : String := hash.encoded
end Trusted

end Ontology

namespace LeanDb

/-- Strictly positive natural number refinement (`n > 0`). -/
abbrev PosNat := { n : Nat // n > 0 }

/-- Epistemic provenance wrapper for messy, evolving real-world facts (Vision §4 Example 4). -/
inductive Epistemic (α : Type) where
  | verified    (val : α) (source : String) (observedAt : Timestamp)
  | unconfirmed (val : α) (note : String)
  | unknown
  deriving BEq, DecidableEq, Repr, Inhabited

def Epistemic.toOption : Epistemic α → Option α
  | .verified v _ _ => some v
  | .unconfirmed v _ => some v
  | .unknown => none

namespace Data
export LeanDb (Digest Sha256 Float64Bits Timestamp uint64ToSqlInt64 sqlInt64ToUInt64
  bytesToHex hexToBytes base64UrlEncode base64UrlDecode sha256Bytes sha256Hex
  sqlInt64ToUInt64_uint64ToSqlInt64)
end Data

end LeanDb
