import LeanDb.Model.ScaledInt
import LeanDb.Pred

/-! SQLite and PostgreSQL share the signed integer column codec. -/

namespace LeanDb.Model.ScaledInt

def toInt64 (value : ScaledInt decimals) : Int64 := Int64.ofInt value.raw

@[simp] theorem toInt64_toInt (value : ScaledInt decimals) : value.toInt64.toInt = value.raw := by
  have range := value.valid
  change -9223372036854775808 ≤ value.raw ∧ value.raw ≤ 9223372036854775807 at range
  apply Int64.toInt_ofInt_of_le range.1
  change value.raw < 9223372036854775808
  omega

instance : ColCodec (ScaledInt decimals) where
  sqlType := .integer
  toCol value := .int value.toInt64
  fromCol col := do
    let raw ← fromCol (α := Int64) col
    (ofRaw raw.toInt).mapError (fun _ => "fixed-point value out of signed 64-bit range")
  -- A scale change requires an explicit migration of the stored integers.
  shape := some ("scaled-int-" ++ toString decimals)

instance : LawfulColCodec (ScaledInt decimals) where
  roundTrip value := by
    change (ofRaw value.toInt64.toInt).mapError _ = .ok value
    rw [toInt64_toInt, ofRaw_raw]
    rfl

instance : NonNullCodec (ScaledInt decimals) where
  toCol_ne_null _ h := nomatch h

instance : SqlOrd (ScaledInt decimals) where

instance : LawfulSqlOrd (ScaledInt decimals) where
  order_toCol a b := by
    change some (compareOfLessAndEq a.toInt64 b.toInt64) = some (compareOfLessAndEq a.raw b.raw)
    have same : a.toInt64 = b.toInt64 ↔ a.raw = b.raw := by
      rw [← toInt64_toInt a, ← toInt64_toInt b]
      exact ⟨congrArg Int64.toInt, Int64.toInt.inj⟩
    simp [compareOfLessAndEq, Int64.lt_iff_toInt_lt, same]

end LeanDb.Model.ScaledInt
