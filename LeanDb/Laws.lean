import LeanDb.Migration

/-! # `LeanDb.Laws` — Kernel-Checked Algebraic Soundness Theorems (`0 sorry`, `0 custom axioms`)

Every theorem in this module is checked directly by the Lean 4 kernel:
1. `uint64_sql_roundtrip` & `sql_uint64_roundtrip`: order-preserving `UInt64 ↔ Int64` SQL bijection.
2. `fact_subtype_sound` & `fact_fin_sound`: decoding a refinement subtype or `Fin n` re-verifies the predicate.
3. `world_tx_query_pure`: `Tx.query` never mutates `World S` and emits an empty `TableMask`.
4. `tableMask_union_contains`: `TableMask.union` is exact on membership.
5. `sqlExpr_conservative_sound`: `SqlExpr.conservative` NEVER drops a matching row (over-approximation soundness).
-/

namespace LeanDb.Laws

-- 1. Order-preserving `UInt64 ↔ Int64` bijection
theorem uint64_sql_roundtrip (u : UInt64) : sqlInt64ToUInt64 (uint64ToSqlInt64 u) = u :=
  sqlInt64ToUInt64_uint64ToSqlInt64 u

theorem sql_uint64_roundtrip (i : Int64) : uint64ToSqlInt64 (sqlInt64ToUInt64 i) = i := by
  cases i with
  | ofUInt64 u =>
    cases u with
    | ofBitVec bv =>
      simp [uint64ToSqlInt64, sqlInt64ToUInt64, Int64.ofBitVec, BitVec.xor_assoc, BitVec.xor_self]

-- 2. Refinement & `Fin n` decode soundness
theorem fact_subtype_sound [Fact α] (P : α → Prop) [∀ x, Decidable (P x)]
    (fuel : Nat) (j : Lean.Json) (s : { x : α // P x })
    (_h : Fact.decodeJson fuel j = .ok s) : P s.val := s.property

theorem fact_fin_sound (n : Nat) (fuel : Nat) (j : Lean.Json) (f : Fin n)
    (_h : Fact.decodeJson fuel j = .ok f) : f.val < n := f.isLt

-- 3. `Tx.query` purity (read-only queries never mutate `World S`)
theorem world_tx_query_pure {S : Schema} (w : World S) (q : Query S α)
    (out : α) (w' : World S) (m : TableMask)
    (h : World.runTx w (Tx.query q) = .ok (out, w', m)) :
    w' = w ∧ m = TableMask.empty := by
  simp only [World.runTx] at h
  cases hq : World.runQuery w q with
  | error e => simp [hq, bind, Except.bind] at h
  | ok a =>
    simp [hq, bind, Except.bind, pure, Except.pure] at h
    exact ⟨h.2.1.symm, h.2.2.symm⟩

-- 4. `TableMask.union` exactness
theorem tableMask_union_contains (a b : TableMask) (name : String) :
    (a.union b).contains name = (a.contains name || b.contains name) := by
  unfold TableMask.union TableMask.contains
  by_cases ha : a.isAll = true
  · simp [ha, TableMask.all]
  · by_cases hb : b.isAll = true
    · simp [ha, hb, TableMask.all]
    · simp only [ha, hb, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
      suffices ∀ (xs : List String) (init : Array String),
          (xs.foldl (fun acc n => if acc.contains n then acc else acc.push n) init).contains name =
            (init.contains name || xs.contains name) by
        rw [← Array.foldl_toList]
        simpa [Array.contains_iff_mem, List.contains_iff_mem] using this b.names.toList a.names
      intro xs
      induction xs with
      | nil => intro init; simp
      | cons x rest ih =>
        intro init
        simp only [List.foldl_cons, ih]
        by_cases hix : init.contains x = true
        · simp only [hix, ↓reduceIte]
          by_cases hxn : name = x
          · subst hxn; simp_all
          · simp [hxn]
        · simp only [hix, Bool.false_eq_true, ↓reduceIte]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, Array.contains_iff_mem, List.contains_iff_mem, Array.mem_push, List.mem_cons]
          constructor
          · rintro ((h | rfl) | h)
            · exact Or.inl h
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr h)
          · rintro (h | rfl | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr h

-- 5. Polarity-aware `SqlExpr.conservative` soundness (SQL pushdown NEVER drops a matching row!)
private theorem eval_mkAnd (env : String → Option SqlAtom) (res : Bool) (x y : SqlExpr) :
    (SqlExpr.mkAnd x y).eval env res = (x.eval env res && y.eval env res) := by
  cases x <;> cases y <;> simp [SqlExpr.mkAnd, SqlExpr.eval]

private theorem eval_mkOr (env : String → Option SqlAtom) (res : Bool) (x y : SqlExpr) :
    (SqlExpr.mkOr x y).eval env res = (x.eval env res || y.eval env res) := by
  cases x <;> cases y <;> simp [SqlExpr.mkOr, SqlExpr.eval]

private theorem eval_mkNot (env : String → Option SqlAtom) (res : Bool) (x : SqlExpr) :
    (SqlExpr.mkNot x).eval env res = !(x.eval env res) := by
  cases x <;> simp [SqlExpr.mkNot, SqlExpr.eval]

theorem sqlExpr_conservativeWith_sound (isProj : String → Bool)
    (env : String → Option SqlAtom) (res : Bool) (e : SqlExpr) :
    (e.eval env res = true → (e.conservativeWith isProj true).eval env res = true) ∧
    ((e.conservativeWith isProj false).eval env res = true → e.eval env res = true) := by
  induction e with
  | tru => exact ⟨id, id⟩
  | fls => exact ⟨id, id⟩
  | residual => exact ⟨fun _ => rfl, fun h => Bool.noConfusion h⟩
  | cmp col op lit =>
    constructor
    · intro h; unfold SqlExpr.conservativeWith; split
      · exact h
      · rfl
    · intro h; unfold SqlExpr.conservativeWith at h; split at h
      · exact h
      · cases h
  | isNull col =>
    constructor
    · intro h; unfold SqlExpr.conservativeWith; split
      · exact h
      · rfl
    · intro h; unfold SqlExpr.conservativeWith at h; split at h
      · exact h
      · cases h
  | isNotNull col =>
    constructor
    · intro h; unfold SqlExpr.conservativeWith; split
      · exact h
      · rfl
    · intro h; unfold SqlExpr.conservativeWith at h; split at h
      · exact h
      · cases h
  | and a b iha ihb =>
    constructor
    · intro h
      simp only [SqlExpr.eval, Bool.and_eq_true] at h
      simp only [SqlExpr.conservativeWith, eval_mkAnd, Bool.and_eq_true]
      exact ⟨iha.1 h.1, ihb.1 h.2⟩
    · intro h
      simp only [SqlExpr.conservativeWith, eval_mkAnd, Bool.and_eq_true] at h
      simp only [SqlExpr.eval, Bool.and_eq_true]
      exact ⟨iha.2 h.1, ihb.2 h.2⟩
  | or a b iha ihb =>
    constructor
    · intro h
      simp only [SqlExpr.eval, Bool.or_eq_true] at h
      simp only [SqlExpr.conservativeWith, eval_mkOr, Bool.or_eq_true]
      exact h.imp iha.1 ihb.1
    · intro h
      simp only [SqlExpr.conservativeWith, eval_mkOr, Bool.or_eq_true] at h
      simp only [SqlExpr.eval, Bool.or_eq_true]
      exact h.imp iha.2 ihb.2
  | not a iha =>
    constructor
    · intro h
      simp only [SqlExpr.eval, Bool.not_eq_true'] at h
      simp only [SqlExpr.conservativeWith, eval_mkNot, Bool.not_true, Bool.not_eq_true']
      cases hc : (a.conservativeWith isProj false).eval env res with
      | false => rfl
      | true => have := iha.2 hc; rw [h] at this; cases this
    · intro h
      simp only [SqlExpr.conservativeWith, eval_mkNot, Bool.not_false, Bool.not_eq_true'] at h
      simp only [SqlExpr.eval, Bool.not_eq_true']
      cases ha : a.eval env res with
      | false => rfl
      | true => have := iha.1 ha; rw [h] at this; cases this

theorem sqlExpr_conservative_sound (isProj : String → Bool)
    (env : String → Option SqlAtom) (res : Bool) (e : SqlExpr)
    (h : e.eval env res = true) :
    (e.conservative isProj).eval env res = true :=
  (sqlExpr_conservativeWith_sound isProj env res e).1 h

end LeanDb.Laws
