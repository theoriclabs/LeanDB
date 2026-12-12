import LeanDb.Query

/-! # `LeanDb.Tx` — Typed Atomic Transactions (`Principle 3`)

- `Tx S Out`: composable read+write transaction algebra over schema `S`.
- `Tx.insert` returns `Except UniqueConflict (Row V)` and `Tx.update` returns `Except RevisionConflict (Row V)`
  so conflict handling is explicit in the type system (use `insert!` / `update!` to abort the tx on conflict).
- `World.runTx` executes any `Tx S Out` atomically against `World S`, rolling back completely on error
  and returning the exact `TableMask` of mutated tables on commit.
-/

namespace LeanDb

inductive Tx (S : Schema) : Type → Type 2 where
  | pure {α : Type} (val : α) : Tx S α
  | bind {α β : Type} (m : Tx S α) (k : α → Tx S β) : Tx S β
  | fail {α : Type} (err : DbError) : Tx S α
  | query {α : Type} (q : Query S α) : Tx S α
  | insert {V : Type} [Fact V] (t : Table V) (h : HasTable t S) (v : V) : Tx S (Except UniqueConflict (Row V))
  | upsert {V K : Type} [Fact V] (t : Table V) (h : HasTable t S) (handle : UniqueHandle V K) (v : V) : Tx S (Row V)
  | update {V : Type} [Fact V] (t : Table V) (h : HasTable t S) (id : Id V) (expectedRev : UInt64) (v : V) : Tx S (Except RevisionConflict (Row V))
  | delete {V : Type} [Fact V] (t : Table V) (h : HasTable t S) (id : Id V) : Tx S Bool

instance : Monad (Tx S) where
  pure := Tx.pure
  bind := Tx.bind

namespace Tx

def insertRow [Fact V] (t : Table V) [h : HasTableInst t S] (v : V) : Tx S (Except UniqueConflict (Row V)) :=
  Tx.insert t h.witness v

def insert! [Fact V] (t : Table V) [h : HasTableInst t S] (v : V) : Tx S (Row V) := do
  match ← Tx.insert t h.witness v with
  | .ok r => return r
  | .error c => Tx.fail (.uniqueViolation c)

def upsertRow [Fact V] (t : Table V) [h : HasTableInst t S] (handle : UniqueHandle V K) (v : V) : Tx S (Row V) :=
  Tx.upsert t h.witness handle v

def updateRow [Fact V] (t : Table V) [h : HasTableInst t S] (id : Id V) (expectedRev : UInt64) (v : V) :
    Tx S (Except RevisionConflict (Row V)) :=
  Tx.update t h.witness id expectedRev v

def update! [Fact V] (t : Table V) [h : HasTableInst t S] (id : Id V) (expectedRev : UInt64) (v : V) : Tx S (Row V) := do
  match ← Tx.update t h.witness id expectedRev v with
  | .ok r => return r
  | .error c => Tx.fail (.revisionConflict c)

def deleteRow [Fact V] (t : Table V) [h : HasTableInst t S] (id : Id V) : Tx S Bool :=
  Tx.delete t h.witness id

def get [Fact V] (t : Table V) [h : HasTableInst t S] (id : Id V) : Tx S (Option (Row V)) :=
  Tx.query (Query.get t h.witness id)

def getBy [Fact V] (t : Table V) [h : HasTableInst t S] (handle : UniqueHandle V K) (key : K) : Tx S (Option (Row V)) :=
  Tx.query (Query.getBy t h.witness handle key)

/-- Idempotent insertion into a content-addressed table. Reject digest collisions. -/
def intern [Fact V] (t : Table V) [HasTableInst t S] (v : V) : Tx S (Row V) := do
  if !t.appendOnly || !t.uniques.any (·.name == "uq_content_hash") then
    Tx.fail (.userError s!"{t.name} must be content-addressed")
  if jsonHasDepthSentinel (Fact.toJson v) then Tx.fail (.decodeError t.name .maxDepthExceeded)
  let handle := t.handleOf "uq_content_hash" Table.digestKey
  match ← Tx.getBy t handle (Fact.digestOf v) with
  | none => Tx.insert! t v
  | some row =>
    if Fact.toJsonString row.val != Fact.toJsonString v then
      Tx.fail (.userError s!"digest collision in {t.name}")
    return row
end Tx

/-- Execute a `Tx S Out` atomically against `World S`. Errors roll back completely. -/
def World.runTx {S : Schema} (w : World S) : {Out : Type} → Tx S Out → Except DbError (Out × World S × TableMask)
  | _, .pure a => .ok (a, w, TableMask.empty)
  | _, .fail e => .error e
  | _, .bind m k => do
    let (a, w1, m1) ← World.runTx w m
    let (b, w2, m2) ← World.runTx w1 (k a)
    return (b, w2, m1.union m2)
  | _, .query q => do
    let a ← World.runQuery w q
    return (a, w, TableMask.empty)
  | _, @Tx.insert _ _ _ t h v =>
    letI : HasTableInst t S := ⟨h⟩
    match World.insert (t := t) w v with
    | .ok (row, w') => .ok (.ok row, w', TableMask.singleton t.name)
    | .error (.uniqueViolation c) => .ok (.error c, w, TableMask.empty)
    | .error e => .error e
  | _, @Tx.upsert _ _ _ _ t h handle v =>
    letI : HasTableInst t S := ⟨h⟩
    match World.upsert (t := t) w handle v with
    | .ok (row, w') => .ok (row, w', TableMask.singleton t.name)
    | .error e => .error e
  | _, @Tx.update _ _ _ t h id rev v =>
    letI : HasTableInst t S := ⟨h⟩
    match World.update (t := t) w id rev v with
    | .ok (row, w') => .ok (.ok row, w', TableMask.singleton t.name)
    | .error (.revisionConflict c) => .ok (.error c, w, TableMask.empty)
    | .error e => .error e
  | _, @Tx.delete _ _ _ t h id =>
    letI : HasTableInst t S := ⟨h⟩
    match World.delete (t := t) w id with
    | .ok (deleted, w') => .ok (deleted, w', if deleted then TableMask.singleton t.name else TableMask.empty)
    | .error e => .error e

end LeanDb
