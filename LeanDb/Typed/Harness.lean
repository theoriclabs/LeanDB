import LeanDb.Typed.Txn

/-! # Execution-equals-meaning harness (M14b) — DEPRECATED

**Deprecated (LeanDB 0.11, removed in the next minor release).** A parallel legacy surface
reachable only from the `LeanDb` umbrella import. New code and new tests use the canonical
path: `LeanDb.Model` programs, compared in memory and on SQLite by `TestsModel/*`
(`TestsModel.Twin`). See `docs/CANONICAL_SURFACES.md`.

Compare `Txn.run` against `Txn.denote` on a well-formed `DbState`: same
answer, same failure constructor and payload, same final tables.
-/

-- The module's own declarations refer to each other.
set_option linter.deprecated false

namespace LeanDb.Harness

@[deprecated "LeanDb.Harness is the legacy M14 engine test harness, reachable only from the `LeanDb` umbrella; new tests use `TestsModel/*` (see docs/CANONICAL_SURFACES.md). It is removed in the next minor release." (since := "0.11.0")]
def tableEq {α} [Entity α] [BEq α] (a b : Table α) : Bool :=
  a.next == b.next && a.rows.length == b.rows.length &&
    (a.rows.zip b.rows).all fun (x, y) => x.id == y.id && x.val == y.val

/-- Structural comparison of one entity via lawful `DbState.get`. -/
@[deprecated "LeanDb.Harness is the legacy M14 engine test harness, reachable only from the `LeanDb` umbrella; new tests use `TestsModel/*` (see docs/CANONICAL_SURFACES.md). It is removed in the next minor release." (since := "0.11.0")]
def getEq {s α} [IsSchema s] [Entity α] [BEq α] [IsSchema.Has s α]
    (a b : DbState s) : Bool :=
  tableEq (DbState.get (α := α) a) (DbState.get (α := α) b)

@[deprecated "LeanDb.Harness is the legacy M14 engine test harness, reachable only from the `LeanDb` umbrella; new tests use `TestsModel/*` (see docs/CANONICAL_SURFACES.md). It is removed in the next minor release." (since := "0.11.0")]
def storedEq {α} [BEq α] (a b : Stored α) : Bool :=
  a.id == b.id && a.val == b.val

@[deprecated "LeanDb.Harness is the legacy M14 engine test harness, reachable only from the `LeanDb` umbrella; new tests use `TestsModel/*` (see docs/CANONICAL_SURFACES.md). It is removed in the next minor release." (since := "0.11.0")]
def validEq {α} [Entity α] [BEq α] (a b : Valid α) : Bool :=
  storedEq a.toStored b.toStored

@[deprecated "LeanDb.Harness is the legacy M14 engine test harness, reachable only from the `LeanDb` umbrella; new tests use `TestsModel/*` (see docs/CANONICAL_SURFACES.md). It is removed in the next minor release." (since := "0.11.0")]
def optValidEq {α} [Entity α] [BEq α] : Option (Valid α) → Option (Valid α) → Bool
  | none, none => true
  | some a, some b => validEq a b
  | _, _ => false

@[deprecated "LeanDb.Harness is the legacy M14 engine test harness, reachable only from the `LeanDb` umbrella; new tests use `TestsModel/*` (see docs/CANONICAL_SURFACES.md). It is removed in the next minor release." (since := "0.11.0")]
def optStoredEq {α} [BEq α] : Option (Stored α) → Option (Stored α) → Bool
  | none, none => true
  | some a, some b => storedEq a b
  | _, _ => false

instance {α} [BEq α] : BEq (Stored α) where
  beq := storedEq

@[deprecated "LeanDb.Harness is the legacy M14 engine test harness, reachable only from the `LeanDb` umbrella; new tests use `TestsModel/*` (see docs/CANONICAL_SURFACES.md). It is removed in the next minor release." (since := "0.11.0")]
def exceptEq {ε α} (eqE : ε → ε → Bool) (eqA : α → α → Bool) :
    Except ε α → Except ε α → Bool
  | .ok a, .ok b => eqA a b
  | .error e, .error f => eqE e f
  | _, _ => false

/-- Compare two `DbState`s on the listed entities. -/
@[deprecated "LeanDb.Harness is the legacy M14 engine test harness, reachable only from the `LeanDb` umbrella; new tests use `TestsModel/*` (see docs/CANONICAL_SURFACES.md). It is removed in the next minor release." (since := "0.11.0")]
def stateEq {s} [IsSchema s] (st₁ st₂ : DbState s)
    (checks : List (DbState s → DbState s → Bool)) : Bool :=
  checks.all (fun c => c st₁ st₂)

@[deprecated "LeanDb.Harness is the legacy M14 engine test harness, reachable only from the `LeanDb` umbrella; new tests use `TestsModel/*` (see docs/CANONICAL_SURFACES.md). It is removed in the next minor release." (since := "0.11.0")]
structure Rng where
  n : UInt32

@[deprecated "LeanDb.Harness is the legacy M14 engine test harness, reachable only from the `LeanDb` umbrella; new tests use `TestsModel/*` (see docs/CANONICAL_SURFACES.md). It is removed in the next minor release." (since := "0.11.0")]
def Rng.ofNat (seed : Nat) : Rng := ⟨UInt32.ofNat seed⟩

@[deprecated "LeanDb.Harness is the legacy M14 engine test harness, reachable only from the `LeanDb` umbrella; new tests use `TestsModel/*` (see docs/CANONICAL_SURFACES.md). It is removed in the next minor release." (since := "0.11.0")]
def Rng.next (r : Rng) : Rng × Nat :=
  let n' := r.n * 1664525 + 1013904223
  (⟨n'⟩, n'.toNat)

@[deprecated "LeanDb.Harness is the legacy M14 engine test harness, reachable only from the `LeanDb` umbrella; new tests use `TestsModel/*` (see docs/CANONICAL_SURFACES.md). It is removed in the next minor release." (since := "0.11.0")]
def Rng.nat (r : Rng) (lo hi : Nat) : Rng × Nat :=
  let (r, n) := r.next
  if hi ≤ lo then (r, lo)
  else (r, lo + n % (hi - lo + 1))

@[deprecated "LeanDb.Harness is the legacy M14 engine test harness, reachable only from the `LeanDb` umbrella; new tests use `TestsModel/*` (see docs/CANONICAL_SURFACES.md). It is removed in the next minor release." (since := "0.11.0")]
def Rng.bool (r : Rng) : Rng × Bool :=
  let (r, n) := r.next
  (r, n % 2 == 0)

/-- `checkWF` after a completed program. Production `load` must be WF. -/
@[deprecated "LeanDb.Harness is the legacy M14 engine test harness, reachable only from the `LeanDb` umbrella; new tests use `TestsModel/*` (see docs/CANONICAL_SURFACES.md). It is removed in the next minor release." (since := "0.11.0")]
def requireWF {s} [IsSchema s] (st : DbState s) (msg : String) : DbM Unit :=
  unless DbState.checkWF st do
    throw (.sqlite s!"FAIL: {msg}: DbState.checkWF failed")

end LeanDb.Harness
