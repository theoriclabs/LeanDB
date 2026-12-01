import LeanDb.Model.Filter

namespace LeanDb.Model
open Ontology

/-- Fixed-point value in units of `10^-decimals`, bounded by a signed SQL integer. -/
structure ScaledInt (decimals : Nat) where
  private mk ::
  raw : Int
  valid : int64Min ≤ raw ∧ raw ≤ int64Max
  deriving BEq, DecidableEq, Repr

namespace ScaledInt

def ofRaw (raw : Int) : Validation (ScaledInt decimals) :=
  if valid : int64Min ≤ raw ∧ raw ≤ int64Max then .ok ⟨raw, valid⟩
  else Validation.fail "scaled_int.out_of_range"

theorem ofRaw_raw (value : ScaledInt decimals) : ofRaw value.raw = .ok value := by
  cases value
  simp [ofRaw, *]

instance : Ord (ScaledInt decimals) := ⟨fun a b => compareOfLessAndEq a.raw b.raw⟩
instance : LT (ScaledInt decimals) := ⟨fun a b => a.raw < b.raw⟩
instance : LE (ScaledInt decimals) := ⟨fun a b => a.raw ≤ b.raw⟩
instance (a b : ScaledInt decimals) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.raw < b.raw))
instance (a b : ScaledInt decimals) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.raw ≤ b.raw))

/-- Parse canonical signed decimal digits representing raw units. -/
def parse (text : String) : Validation (ScaledInt decimals) := do
  let some raw := JsonWire.decimalInt? text | Validation.fail "scaled_int.invalid_integer"
  unless toString raw == text do Validation.fail "scaled_int.noncanonical_integer"
  ofRaw raw

instance : Domain (ScaledInt decimals) where
  typeId := ⟨"leandb", "ScaledInt." ++ toString decimals⟩

/-- A decimal string preserves all 64 bits through JSON/JavaScript. The scale is
    declared by the type and its wire schema. -/
instance : Wire (ScaledInt decimals) :=
  ⟨(Codec.string.checked parse (toString ·.raw)).named (HasTypeId.typeId (α := ScaledInt decimals))⟩

/-- `ScaledInt.valid` already bounds the raw value to signed 64 bits, so it is encoded
    directly, with no runtime range check (LeanJS-portable). -/
instance : SqlScalar (ScaledInt decimals) where
  kind := .integer
  encode value := .ok (some (.integer value.raw))

instance : FieldType (ScaledInt decimals) := ⟨.scalar, ⟨.number, true⟩⟩

/-- Exact signed difference in raw units, including differences outside SQL range. -/
def diff (actual baseline : ScaledInt decimals) : Int := actual.raw - baseline.raw

/-- Exact magnitude in raw units, including the magnitude of the minimum SQL integer. -/
def abs (value : ScaledInt decimals) : Nat := value.raw.natAbs

/-- Signed change relative to the magnitude of the baseline, in percentage
    units with `places` decimal places. Truncates toward zero. Zero baseline
    has no percentage change. -/
def percentChange (actual baseline : ScaledInt decimals) (places : Nat := 0) : Option Int :=
  if baseline.raw == 0 then none
  else some ((actual.diff baseline * Int.ofNat (100 * 10 ^ places)).tdiv (Int.ofNat baseline.abs))

/-- Signed change in basis points, with the same rounding as `percentChange`. -/
def basisPoints (actual baseline : ScaledInt decimals) : Option Int :=
  actual.percentChange baseline 2

end ScaledInt
end LeanDb.Model
