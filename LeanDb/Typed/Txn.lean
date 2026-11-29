import LeanDb.Typed.Read
import LeanDb.Typed.Write
import LeanDb.Runtime

/-! # Transaction programs (M14b)

`Txn σ s ε α` reads and writes over schema `s`, may abort with `ε`, and
is all-or-nothing. `σ` is an ST-style transaction index: `Current σ α`
handles cannot leave `Txn.run` (rank-2). `Read` embeds; writes take
`Checked α`.
-/

namespace LeanDb

/-- A row this transaction has seen. Carries the invariant proof from
    the read. Coerces to `Stored α` and `Valid α`. Cannot leave
    `Txn.run` (`{σ : Type} → Txn σ s ε α`). The constructor is private:
    the only `Current`s are those `Txn` hands out. -/
structure Current (σ : Type) (α : Type) [Entity α] where
  private mk ::
  stored : Stored α
  property : Invariant α stored.val

def Current.id {σ α} [Entity α] (c : Current σ α) : Id α := c.stored.id

def Current.val {σ α} [Entity α] (c : Current σ α) : α := c.stored.val

def Current.toStored {σ α} [Entity α] (c : Current σ α) : Stored α := c.stored

def Current.toValid {σ α} [Entity α] (c : Current σ α) : Valid α :=
  ⟨c.stored, c.property⟩

def Current.ofValid {σ α} [Entity α] (v : Valid α) : Current σ α :=
  ⟨v.stored, v.property⟩

instance {σ α} [Entity α] : CoeOut (Current σ α) (Stored α) where
  coe := Current.toStored

instance {σ α} [Entity α] : CoeOut (Current σ α) (Valid α) where
  coe := Current.toValid

/-- Reads and writes over schema `s`. Aborts with `ε` discard every write. -/
inductive Txn (σ : Type) (s : Type) [IsSchema s] (ε : Type) : Type → Type 1 where
  | pure : α → Txn σ s ε α
  | bind : Txn σ s ε α → (α → Txn σ s ε β) → Txn σ s ε β
  | liftRead : Read s α → Txn σ s ε α
  | get (α : Type) [Entity α] [IsSchema.Has s α]
      (id : Id α) : Txn σ s ε (Option (Current σ α))
  | lookup (α : Type) [Entity α] [HasUnique α] [IsSchema.Has s α]
      (ix : Unique α) (key : Unique.Key ix) : Txn σ s ε (Option (Current σ α))
  | throw : ε → Txn σ s ε α
  | orAbort : Txn σ s ε (Except E α) → (E → ε) → Txn σ s ε α
  | orElse : Txn σ s ε (Except E α) → (E → Txn σ s ε α) → Txn σ s ε α
  | insert (α : Type) [Entity α] [HasUnique α] [HasForeignKey α]
      [IsSchema.Has s α]
      (v : Checked α) : Txn σ s ε (Except (InsertError α) (Current σ α))
  | update (α : Type) [Entity α] [HasUnique α] [HasForeignKey α]
      [IsSchema.Has s α]
      (old : Valid α) (new : Checked α) :
      Txn σ s ε (Except (UpdateError α) (Stored α))
  | set (α : Type) [Entity α] [HasUnique α] [HasForeignKey α]
      [IsSchema.Has s α]
      (row : Current σ α) (new : Checked α) :
      Txn σ s ε (Except (SetError α (Fields.all α)) (Current σ α))
  /-- Write only the columns in `fs`. `new` supplies those columns (it is
      a full `Checked` row); the stored row is `Fields.apply fs old new.val`,
      so a different value of a non-written field in `new` is discarded.
      The merged row stays `Checked` for invariants that do not mix
      written and unwritten fields — callers typically build `new` as
      `{old with f := v}`, which makes merge equal `new`. -/
  | patch (α : Type) [Entity α] [HasUnique α] [HasForeignKey α]
      [IsSchema.Has s α]
      (row : Current σ α) (fs : Fields α) (new : Checked α) :
      Txn σ s ε (Except (SetError α fs) (Current σ α))
  | append (α : Type) [Entity α] [HasListField α] [HasUnique α] [HasForeignKey α]
      [IsSchema.Has s α]
      (old : Valid α) (new : Checked α) :
      Txn σ s ε (Except (AppendError α) (Stored α))
  /-- Finalize one model entity's revision in this transaction. -/
  | bumpEntityRevision (entity : String) : Txn σ s ε Nat
  | delete (α : Type) [Entity α] [HasReferencedBy s α] [IsSchema.Has s α]
      (id : Id α) : Txn σ s ε (Except (DeleteError s α) (Stored α))

instance {σ s ε : Type} [IsSchema s] : Monad (Txn σ s ε) where
  pure := .pure
  bind := .bind

namespace Txn

def ofRead {σ s ε α} [IsSchema s] (r : Read s α) : Txn σ s ε α := .liftRead r

instance {σ s ε α} [IsSchema s] : Coe (Read s α) (Txn σ s ε α) where
  coe := ofRead

/-- Insert when the schema makes `InsertError` uninhabited. `IsEmpty` is
    generated for tables with no unique index and no `Ref`. -/
def insertNew {σ s ε α} [Entity α] [HasUnique α] [HasForeignKey α]
    [IsSchema s] [IsSchema.Has s α]
    [IsEmpty (InsertError α)] (v : Checked α) : Txn σ s ε (Current σ α) :=
  Txn.bind (.insert α v) fun
    | .ok row => Txn.pure row
    | .error e => IsEmpty.elim e

end Txn

/-- Lift a checked/`Except` value into the transaction, aborting on error. -/
def Except.orAbort {σ s ε E α} [IsSchema s] (x : Except E α) (f : E → ε) : Txn σ s ε α :=
  match x with
  | .ok a => Txn.pure a
  | .error e => Txn.throw (f e)

/-! ## Pure meaning -/

namespace Txn

def parentEq {α} [Entity α] (a b : α) : Bool :=
  Entity.encode a == Entity.encode b

def firstDuplicate {s α} [IsSchema s] [Entity α] [HasUnique α] [IsSchema.Has s α]
    (v : α) (st : DbState s) (except : Option (Id α)) : Option (Unique α × Id α) :=
  Unique.all α |>.findSome? fun ix =>
    let enc := Unique.encodeKey ix (Unique.keyOf ix v)
    (DbState.get (α := α) st).rows.findSome? fun r =>
      if except == some r.id then none
      else if Unique.keyClash (Unique.encodeKey ix (Unique.keyOf ix r.val)) enc then
        some (ix, r.id)
      else none

def fkMissing {s α} [IsSchema s] [Entity α] [hf : HasForeignKey α]
    (fk : hf.ForeignKey) (v : α) (st : DbState s) : Bool :=
  match hf.get fk v with
  | none => false
  | some tgt =>
      let inst := hf.targetEntity fk
      let name := @Entity.tableName (hf.Target fk) inst
      !DbState.containsId st name tgt.toInt64

def firstMissingRef {s α} [IsSchema s] [Entity α] [HasForeignKey α]
    (v : α) (st : DbState s) : Option (ForeignKey α) :=
  ForeignKey.all α |>.find? (fkMissing · v st)

def firstDuplicateTouching {s α} [IsSchema s] [Entity α] [HasUnique α] [IsSchema.Has s α]
    (fs : Fields α) (v : α) (st : DbState s) (except : Option (Id α)) :
    Option (Unique.Touching fs × Id α) :=
  if hAny : Unique.anyTouch (α := α) fs then
    Unique.all α |>.findSome? fun ix =>
      if h : Unique.touches ix fs then
        let enc := Unique.encodeKey ix (Unique.keyOf ix v)
        (DbState.get (α := α) st).rows.findSome? fun r =>
          if except == some r.id then none
          else if Unique.keyClash (Unique.encodeKey ix (Unique.keyOf ix r.val)) enc then
            some (Unique.toTouching ix h hAny, r.id)
          else none
      else none
  else none

def firstMissingWithin {s α} [IsSchema s] [Entity α] [HasForeignKey α]
    (fs : Fields α) (v : α) (st : DbState s) : Option (ForeignKey.Within fs) :=
  if hAny : ForeignKey.anyWithin (α := α) fs then
    ForeignKey.all α |>.findSome? fun fk =>
      if h : ForeignKey.within fk fs then
        if fkMissing fk v st then some (ForeignKey.toWithin fk h hAny) else none
      else none
  else none

def listsMoved {α} [Entity α] (stored old : α) : Bool :=
  (Entity.children (α := α)).any fun link =>
    link.rows stored != link.rows old

def firstNotAppend {α} [Entity α] [HasListField α] (old new : α) : Option (ListField α) :=
  (Entity.children (α := α)).findSome? fun link =>
    let before := link.rows old
    let after := link.rows new
    if before.size ≤ after.size && after.extract 0 before.size == before then none
    else ListField.all α |>.find? (fun f => ListField.table f == link.table)

def firstRestricted {s α} [IsSchema s] [HasReferencedBy s α]
    (st : DbState s) (id : Id α) : Option (ReferencedBy.Restricting s α × Nat) :=
  if hAny : ReferencedBy.anyRestrict s α then
    ReferencedBy.all s α |>.findSome? fun r =>
      if h : ReferencedBy.restricts r then
        let n := ReferencedBy.count r st id
        if n == 0 then none else some (ReferencedBy.toRestricting r h hAny, n)
      else none
  else none

def replaceRow {s α} [IsSchema s] [Entity α] [IsSchema.Has s α]
    (st : DbState s) (id : Id α) (c : Checked α) : DbState s :=
  let tbl := DbState.get (α := α) st
  st.set { tbl with rows := tbl.rows.map fun r =>
    if r.id == id then Valid.ofChecked id c else r }

def replaceValid {s α} [IsSchema s] [Entity α] [IsSchema.Has s α]
    (st : DbState s) (v : Valid α) : DbState s :=
  let tbl := DbState.get (α := α) st
  st.set { tbl with rows := tbl.rows.map fun r => if r.id == v.id then v else r }

def removeRow {s α} [IsSchema s] [Entity α] [IsSchema.Has s α]
    (st : DbState s) (id : Id α) : DbState s :=
  let tbl := DbState.get (α := α) st
  st.set { tbl with rows := tbl.rows.filter (fun r => !(r.id == id)) }

/-- Drop `id` from packed table `t`. -/
def eraseAt {s : Type} [i : IsSchema s]
    (st : DbState s) (t : Fin i.nTables) (id : Int64) : DbState s :=
  let p := i.pack t
  { st with tables := fun t2 =>
      if h : t2 = t then h ▸ Table.eraseIdP p (st.tables t) id
      else st.tables t2 }

/-- True when packed table `t` still contains this id. -/
def hasIdAt {s : Type} [i : IsSchema s]
    (st : DbState s) (t : Fin i.nTables) (id : Int64) : Bool :=
  let p := i.pack t
  (@Table.rows p.ty p.entity (st.tables t)).any fun r =>
    (@Valid.id p.ty p.entity r).toInt64 == id

/-- Remove `id` from table `t`, then recursively remove rows that
    cascade-reference it. The current row is erased *before* the
    recursive walk, so a cycle cannot re-enter it: each row is
    deleted at most once.

    Fuel is `st.rowCount`. Recursion happens only after the current
    row is gone, so the depth on remaining rows is at most the number
    of still-present rows, which is ≤ the starting `rowCount`. The
    fuel-0 branch is totality only (delete this id); it is not a
    distinct SQLite fallback. DDL does not emit cascade cycles;
    the same bound covers a cyclic graph of rows. -/
def deleteAt {s : Type} [i : IsSchema s]
    (st : DbState s) (t : Fin i.nTables) (id : Int64) : DbState s :=
  let rec go (fuel : Nat) (st : DbState s) (t : Fin i.nTables) (id : Int64) :
      DbState s :=
    if !hasIdAt (s := s) st t id then st
    else
      match fuel with
      | 0 => eraseAt (s := s) st t id
      | fuel + 1 =>
          let pDel := i.pack t
          let delName := @Entity.tableName pDel.ty pDel.entity
          let st := eraseAt (s := s) st t id
          i.tables.foldl (init := st) fun st t' =>
            let p' := i.pack t'
            let hf := p'.foreignKey
            hf.all.toList.foldl (init := st) fun st fk =>
              if @ForeignKey.cascade p'.ty p'.entity hf fk then
                let inst := hf.targetEntity fk
                let tgtName := @Entity.tableName (hf.Target fk) inst
                if tgtName == delName then
                  let tbl' := st.tables t'
                  let victims := (@Table.rows p'.ty p'.entity tbl').filter fun row =>
                    match @ForeignKey.get p'.ty p'.entity hf fk
                        (@Valid.val p'.ty p'.entity row) with
                    | none => false
                    | some tgt => tgt.toInt64 == id
                  victims.foldl (init := st) fun st row =>
                    go fuel st t' (@Valid.id p'.ty p'.entity row).toInt64
                else st
              else st
  go (DbState.rowCount st) st t id

/-- Remove `id` and every row that cascade-references it. -/
def deleteCascading {s α} [i : IsSchema s] [Entity α] [IsSchema.Has s α]
    [HasReferencedBy s α]
    (st : DbState s) (id : Id α) : DbState s :=
  deleteAt (s := s) st (IsSchema.Has.id (s := s) (α := α)) id.toInt64

/-- Assign the next AUTOINCREMENT id. When `next` is 0 or already past
    `natSqlMax`, `Int64.ofNat` would wrap: leave the table unchanged so
    `WF` (`nextOk`) stays closed. That branch is unreachable from `empty`
    in fewer than `natSqlMax` inserts. -/
def assign {s α} [IsSchema s] [Entity α] [IsSchema.Has s α] (st : DbState s) (c : Checked α) :
    Valid α × DbState s :=
  let tbl := DbState.get (α := α) st
  let id : Id α := ⟨Int64.ofNat tbl.next⟩
  let row := Valid.ofChecked id c
  if _h : tbl.next = 0 ∨ natSqlMax < tbl.next then
    (row, st)
  else
    (row, st.set { next := tbl.next + 1, rows := tbl.rows ++ [row] })

/-- Inner interpreter; `st0` is the state at the start of the program (abort). -/
def denote.go {σ s ε : Type} [IsSchema s] (st0 : DbState s) :
    {α : Type} → Txn σ s ε α → DbState s → Except ε α × DbState s
  | _, .pure a, st => (.ok a, st)
  | _, .bind m f, st =>
      match denote.go st0 m st with
      | (.error e, st') => (.error e, st')
      | (.ok a, st') => denote.go st0 (f a) st'
  | _, .liftRead r, st => (.ok (Read.denote (s := s) r st), st)
  | _, @Txn.get _ _ _ _ α _ent _has id, st =>
      let found := (@DbState.get s α inferInstance _ent _has st).rows.find? (·.id == id)
      (.ok (found.map Current.ofValid), st)
  | _, @Txn.lookup _ _ _ _ α _ent _hu _has ix key, st =>
      let found := @Read.lookupDenote s α inferInstance _ent _hu _has st ix key
      (.ok (found.map Current.ofValid), st)
  | _, .throw e, _ => (.error e, st0)
  | _, .orAbort m f, st =>
      match denote.go st0 m st with
      | (.error e, st') => (.error e, st')
      | (.ok (.error err), _) => (.error (f err), st0)
      | (.ok (.ok a), st') => (.ok a, st')
  | _, .orElse m g, st =>
      match denote.go st0 m st with
      | (.error e, st') => (.error e, st')
      | (.ok (.error err), st') => denote.go st0 (g err) st'
      | (.ok (.ok a), st') => (.ok a, st')
  | _, @Txn.insert _ _ _ _ α _ent _hu _hf _has v, st =>
      match @firstDuplicate s α inferInstance _ent _hu _has v.val st none with
      | some (ix, holder) => (.ok (.error (.duplicate ix holder)), st)
      | none =>
          match @firstMissingRef s α inferInstance _ent _hf v.val st with
          | some fk => (.ok (.error (.missingRef fk)), st)
          | none =>
              let (row, st') := @assign s α inferInstance _ent _has st v
              (.ok (.ok (Current.ofValid row)), st')
  | _, @Txn.update _ _ _ _ α _ent _hu _hf _has old new, st =>
      match (@DbState.get s α inferInstance _ent _has st).rows.find? (·.id == old.id) with
      | none => (.ok (.error .gone), st)
      | some cur =>
          if !@parentEq α _ent cur.val old.val then
            (.ok (.error (.stale cur.toStored)), st)
          else
            match @firstDuplicate s α inferInstance _ent _hu _has new.val st (some old.id) with
            | some (ix, holder) => (.ok (.error (.duplicate ix holder)), st)
            | none =>
                match @firstMissingRef s α inferInstance _ent _hf new.val st with
                | some fk => (.ok (.error (.missingRef fk)), st)
                | none =>
                    let st' := @replaceRow s α inferInstance _ent _has st old.id new
                    (.ok (.ok ⟨old.id, new.val⟩), st')
  | _, @Txn.set _ _ _ _ α _ent _hu _hf _has row new, st =>
      match (@DbState.get s α inferInstance _ent _has st).rows.find? (·.id == row.id) with
      | none => (.ok (.error .gone), st)
      | some _ =>
          match @firstDuplicateTouching s α inferInstance _ent _hu _has (Fields.all α) new.val st (some row.id) with
          | some (ix, holder) => (.ok (.error (.duplicate ix holder)), st)
          | none =>
              match @firstMissingWithin s α inferInstance _ent _hf (Fields.all α) new.val st with
              | some fk => (.ok (.error (.missingRef fk)), st)
              | none =>
                  let st' := @replaceRow s α inferInstance _ent _has st row.id new
                  (.ok (.ok ⟨⟨row.id, new.val⟩, new.property⟩), st')
  | _, @Txn.patch _ _ _ _ α _ent _hu _hf _has row fs new, st =>
      match (@DbState.get s α inferInstance _ent _has st).rows.find? (·.id == row.id) with
      | none => (.ok (.error .gone), st)
      | some cur =>
          let merged := @Fields.apply α _ent fs cur.val new.val
          match @firstDuplicateTouching s α inferInstance _ent _hu _has fs merged st (some row.id) with
          | some (ix, holder) => (.ok (.error (.duplicate ix holder)), st)
          | none =>
              match @firstMissingWithin s α inferInstance _ent _hf fs merged st with
              | some fk => (.ok (.error (.missingRef fk)), st)
              | none =>
                  match Entity.check α merged with
                  | .error why => (.ok (.error (.invalid why)), st)
                  | .ok c =>
                      let v := Valid.ofChecked row.id c
                      let st' := @replaceValid s α inferInstance _ent _has st v
                      (.ok (.ok (Current.ofValid v)), st')
  | _, @Txn.append _ _ _ _ α _ent _hl _hu _hf _has old new, st =>
      match (@DbState.get s α inferInstance _ent _has st).rows.find? (·.id == old.id) with
      | none => (.ok (.error .gone), st)
      | some cur =>
          if !@parentEq α _ent cur.val old.val || @listsMoved α _ent cur.val old.val then
            (.ok (.error (.stale cur.toStored)), st)
          else
            match @firstNotAppend α _ent _hl old.val new.val with
            | some lf => (.ok (.error (.notAppend lf)), st)
            | none =>
                match @firstDuplicate s α inferInstance _ent _hu _has new.val st (some old.id) with
                | some (ix, holder) => (.ok (.error (.duplicate ix holder)), st)
                | none =>
                    match @firstMissingRef s α inferInstance _ent _hf new.val st with
                    | some fk => (.ok (.error (.missingRef fk)), st)
                    | none =>
                        let st' := @replaceRow s α inferInstance _ent _has st old.id new
                        (.ok (.ok ⟨old.id, new.val⟩), st')
  | _, .bumpEntityRevision entity, st =>
      let (revision, next) := st.bumpEntityRevision entity
      (.ok revision, next)
  | _, @Txn.delete _ _ _ _ α _ent _hr _has id, st =>
      match (@DbState.get s α inferInstance _ent _has st).rows.find? (·.id == id) with
      | none => (.ok (.error .gone), st)
      | some row =>
          match @firstRestricted s α inferInstance _hr st id with
          | some (who, n) => (.ok (.error (.restricted who n)), st)
          | none => (.ok (.ok row.toStored), @deleteCascading s α inferInstance _ent _has _hr st id)

/-- Pure meaning. An abort (`throw` / `orAbort`) returns the original state. -/
def denote {σ s ε α : Type} [IsSchema s] (p : Txn σ s ε α) (st : DbState s) :
    Except ε α × DbState s :=
  denote.go (σ := σ) (s := s) (ε := ε) st p st

/-! ## Execution -/

def firstDuplicateDb {α} [Entity α] [HasUnique α]
    (v : α) (except : Option (Id α)) : Db (Option (Unique α × Id α)) :=
  Unique.all α |>.foldlM (m := Db) (init := none) fun acc ix => do
    match acc with
    | some _ => return acc
    | none =>
        let rows ← selectP (ts := [α]) (Unique.predOf ix (Unique.keyOf ix v))
        match rows.find? (fun r => !(except == some r.id)) with
        | none => return none
        | some r => return some (ix, r.id)

def fkExistsDb {α} [Entity α] [hf : HasForeignKey α] (fk : hf.ForeignKey) (v : α) : Db Bool := do
  match hf.get fk v with
  | none => return true
  | some tgt =>
      let inst := hf.targetEntity fk
      let row ← @LeanDb.get (hf.Target fk) inst tgt
      return row.isSome

def firstMissingRefDb {α} [Entity α] [HasForeignKey α] (v : α) :
    Db (Option (ForeignKey α)) :=
  ForeignKey.all α |>.foldlM (m := Db) (init := none) fun acc fk => do
    match acc with
    | some _ => return acc
    | none =>
        if ← fkExistsDb fk v then return none else return some fk

def firstDuplicateTouchingDb {α} [Entity α] [HasUnique α]
    (fs : Fields α) (v : α) (except : Option (Id α)) :
    Db (Option (Unique.Touching fs × Id α)) :=
  if hAny : Unique.anyTouch (α := α) fs then
    Unique.all α |>.foldlM (m := Db) (init := none) fun acc ix => do
      match acc with
      | some _ => return acc
      | none =>
          if h : Unique.touches ix fs then
            let rows ← selectP (ts := [α]) (Unique.predOf ix (Unique.keyOf ix v))
            match rows.find? (fun r => !(except == some r.id)) with
            | none => return none
            | some r => return some (Unique.toTouching ix h hAny, r.id)
          else
            return none
  else
    (Pure.pure (f := Db) none)

def firstMissingWithinDb {α} [Entity α] [HasForeignKey α]
    (fs : Fields α) (v : α) : Db (Option (ForeignKey.Within fs)) :=
  if hAny : ForeignKey.anyWithin (α := α) fs then
    ForeignKey.all α |>.foldlM (m := Db) (init := none) fun acc fk => do
      match acc with
      | some _ => return acc
      | none =>
          if h : ForeignKey.within fk fs then
            if ← fkExistsDb fk v then return none
            else return some (ForeignKey.toWithin fk h hAny)
          else
            return none
  else
    (Pure.pure (f := Db) none)

/-- The restrict count a delete runs for one inbound key (for `EXPLAIN QUERY
    PLAN`; it is answered from the key's index, `TableSpec.fkIndexDdl`). -/
def _root_.LeanDb.ReferencedBy.countSql {s α} [IsSchema s] [HasReferencedBy s α] (r : ReferencedBy s α) : String :=
  s!"SELECT COUNT(*) FROM {quoteIdent (ReferencedBy.sourceName r)} WHERE {quoteIdent (ReferencedBy.columnName r)} = ?"

/-- The statement SQLite runs for a cascading inbound key when the referenced
    row is deleted (`ON DELETE CASCADE` deletes `WHERE <key> = old.id`). The
    executor does not prepare it; it exists so tests can ask for its plan. -/
def _root_.LeanDb.ReferencedBy.cascadeSql {s α} [IsSchema s] [HasReferencedBy s α] (r : ReferencedBy s α) : String :=
  s!"DELETE FROM {quoteIdent (ReferencedBy.sourceName r)} WHERE {quoteIdent (ReferencedBy.columnName r)} = ?"

def countRefsDb {s α} [IsSchema s] [HasReferencedBy s α]
    (r : ReferencedBy s α) (id : Id α) : Db Nat :=
  untrackedSqlite fun db => do
    let sql := ReferencedBy.countSql r
    let stmt ← db.prepare sql
    stmt.bindInt64 1 id.toInt64
    if ← stmt.step then
      return (← stmt.columnInt64 0).toNatClampNeg
    else return 0

def firstRestrictedDb {s α} [IsSchema s] [HasReferencedBy s α] (id : Id α) :
    Db (Option (ReferencedBy.Restricting s α × Nat)) :=
  if hAny : ReferencedBy.anyRestrict s α then
    ReferencedBy.all s α |>.foldlM (m := Db) (init := none) fun acc r => do
      match acc with
      | some _ => return acc
      | none =>
          if h : ReferencedBy.restricts r then
            let n ← countRefsDb r id
            if n == 0 then return none
            else return some (ReferencedBy.toRestricting r h hAny, n)
          else return none
  else
    (Pure.pure (f := Db) none)

def insertExec {σ α} [Entity α] [HasUnique α] [HasForeignKey α]
    (v : Checked α) : Db (Except (InsertError α) (Current σ α)) :=
  withTransaction do
    match ← firstDuplicateDb v.val none with
    | some (ix, holder) => return .error (.duplicate ix holder)
    | none =>
        match ← firstMissingRefDb v.val with
        | some fk => return .error (.missingRef fk)
        | none =>
            let row ← LeanDb.insert α v.val
            return .ok ⟨⟨row.id, v.val⟩, v.property⟩

def updateExec {α} [Entity α] [HasUnique α] [HasForeignKey α]
    (old : Valid α) (new : Checked α) : Db (Except (UpdateError α) (Stored α)) :=
  withTransaction do
    match ← LeanDb.get old.id with
    | none => return .error .gone
    | some cur =>
        if !parentEq cur.val old.val then
          return .error (.stale cur)
        match ← firstDuplicateDb new.val (some old.id) with
        | some (ix, holder) => return .error (.duplicate ix holder)
        | none =>
            match ← firstMissingRefDb new.val with
            | some fk => return .error (.missingRef fk)
            | none =>
                let row ← LeanDb.update old.toStored new.val
                return .ok row

def setExec {σ α} [Entity α] [HasUnique α] [HasForeignKey α]
    (row : Current σ α) (fs : Fields α) (new : Checked α) :
    Db (Except (SetError α fs) (Current σ α)) :=
  withTransaction do
    match ← LeanDb.get row.id with
    | none => return .error .gone
    | some cur =>
        match ← firstDuplicateTouchingDb fs new.val (some row.id) with
        | some (ix, holder) => return .error (.duplicate ix holder)
        | none =>
            match ← firstMissingWithinDb fs new.val with
            | some fk => return .error (.missingRef fk)
            | none =>
                let written ← LeanDb.update cur new.val
                return .ok ⟨⟨written.id, new.val⟩, new.property⟩

/-- `patch`: merge `fs` into the stored row and `UPDATE` only those columns. -/
def patchExec {σ α} [Entity α] [HasUnique α] [HasForeignKey α]
    (row : Current σ α) (fs : Fields α) (new : Checked α) :
    Db (Except (SetError α fs) (Current σ α)) :=
  withTransaction do
    match ← LeanDb.get row.id with
    | none => return .error .gone
    | some cur =>
        let merged := Fields.apply fs cur.val new.val
        match ← firstDuplicateTouchingDb fs merged (some row.id) with
        | some (ix, holder) => return .error (.duplicate ix holder)
        | none =>
            match ← firstMissingWithinDb fs merged with
            | some fk => return .error (.missingRef fk)
            | none =>
                match Entity.check α merged with
                | .error why => return .error (.invalid why)
                | .ok _ =>
                    match ← LeanDb.patch cur.id (Fields.toEnginePatch fs merged) with
                    | .notFound => return .error .gone
                    | .guardFailed => return .error .gone
                    | .updated =>
                        match ← LeanDb.get row.id with
                        | none => return .error .gone
                        | some written =>
                            match Valid.ofStored? written with
                            | some v => return .ok (Current.ofValid v)
                            | none => return .error .gone

def appendExec {α} [Entity α] [HasListField α] [HasUnique α] [HasForeignKey α]
    (old : Valid α) (new : Checked α) : Db (Except (AppendError α) (Stored α)) :=
  withTransaction do
    match ← LeanDb.get old.id with
    | none => return .error .gone
    | some cur =>
        if !parentEq cur.val old.val || listsMoved cur.val old.val then
          return .error (.stale cur)
        match firstNotAppend old.val new.val with
        | some lf => return .error (.notAppend lf)
        | none =>
            match ← firstDuplicateDb new.val (some old.id) with
            | some (ix, holder) => return .error (.duplicate ix holder)
            | none =>
                match ← firstMissingRefDb new.val with
                | some fk => return .error (.missingRef fk)
                | none =>
                    let row ← LeanDb.append old.toStored new.val
                    return .ok row

def deleteExec {s α} [IsSchema s] [Entity α] [HasReferencedBy s α] (id : Id α) :
    Db (Except (DeleteError s α) (Stored α)) :=
  withTransaction do
    match ← LeanDb.get id with
    | none => return .error .gone
    | some row =>
        match ← firstRestrictedDb (s := s) id with
        | some (who, n) => return .error (.restricted who n)
        | none =>
            LeanDb.delete id
            return .ok row

def exec.go {σ s ε : Type} [IsSchema s] :
    {α : Type} → Txn σ s ε α → Db (Except ε α)
  | _, .pure a => (Pure.pure (f := Db) (Except.ok a))
  | _, .bind m f => do
      match ← exec.go m with
      | .error e => return Except.error e
      | .ok a => exec.go (f a)
  | _, .liftRead r => Except.ok <$> Read.exec (s := s) r
  | _, @Txn.get _ _ _ _ α _ent _has id => do
      match ← @LeanDb.get α _ent id with
      | none => return Except.ok none
      | some row =>
          match Valid.ofStored? row with
          | some v => return Except.ok (some (Current.ofValid v))
          | none => DbM.ofExcept (.error (.invariant (Entity.tableName α) "Valid.ofStored?"))
  | _, @Txn.lookup _ _ _ _ α _ent _hu _has ix key => do
      let rows ← selectP (ts := [α]) (@Unique.predOf α _ent _hu ix key)
      match rows[0]? with
      | none => return Except.ok none
      | some row =>
          match Valid.ofStored? row with
          | some v => return Except.ok (some (Current.ofValid v))
          | none => DbM.ofExcept (.error (.invariant (Entity.tableName α) "Valid.ofStored?"))
  | _, .throw e => (Pure.pure (f := Db) (Except.error e))
  | _, .orAbort m f => do
      match ← exec.go m with
      | .error e => return Except.error e
      | .ok (.error err) => return Except.error (f err)
      | .ok (.ok a) => return Except.ok a
  | _, .orElse m g => do
      match ← exec.go m with
      | .error e => return Except.error e
      | .ok (.error err) => exec.go (g err)
      | .ok (.ok a) => return Except.ok a
  | _, @Txn.insert _ _ _ _ α _ent _hu _hf _has v =>
      Except.ok <$> @insertExec σ α _ent _hu _hf v
  | _, @Txn.update _ _ _ _ α _ent _hu _hf _has old new =>
      Except.ok <$> @updateExec α _ent _hu _hf old new
  | _, @Txn.set _ _ _ _ α _ent _hu _hf _has row new =>
      Except.ok <$> @setExec σ α _ent _hu _hf row (Fields.all α) new
  | _, @Txn.patch _ _ _ _ α _ent _hu _hf _has row fs new =>
      Except.ok <$> @patchExec σ α _ent _hu _hf row fs new
  | _, @Txn.append _ _ _ _ α _ent _hl _hu _hf _has old new =>
      Except.ok <$> @appendExec α _ent _hl _hu _hf old new
  | _, .bumpEntityRevision entity => Except.ok <$> RevisionStore.bump entity
  | _, @Txn.delete _ _ _ _ α _ent _hr _has id =>
      Except.ok <$> deleteExec (s := s) (α := α) id

/-- `BEGIN IMMEDIATE`; a SAVEPOINT around each write. Domain abort rolls
    back. Infrastructure problems are `DbFault`, not `ε`. -/
def runPrepared {s ε α env} [IsSchema s] (prepare : Db env)
    (build : {σ : Type} → env → Txn σ s ε α) :
    Db (Except DbFault (Except ε α)) :=
  fun conn => ExceptT.mk do
    let body : DbM (Tx ε α) := do
      -- `transaction` has acquired BEGIN IMMEDIATE before entering this body.
      let environment ← prepare
      match ← exec.go (σ := Unit) (s := s) (ε := ε) (build (σ := Unit) environment) with
      | .ok a => return Tx.commit a
      | .error e => return Tx.abort e
    match ← (LeanDb.transaction body conn).run with
    | .ok r => return .ok (.ok r)
    | .error e => return .ok (.error (DbFault.ofDbError e))

/-- Existing runner, specialized to an environment-free program. -/
def run {s ε α} [IsSchema s] (p : {σ : Type} → Txn σ s ε α) :
    Db (Except DbFault (Except ε α)) :=
  runPrepared (Pure.pure (f := Db) ()) (fun _ => p)

end Txn

/-- Instrument the actual read executor with before/after loads in the same
    deferred snapshot. A successful observation includes successful snapshot
    completion; infrastructure faults are not observations of correspondence. -/
def Read.observe {s α} [IsSchema s] (r : Read s α) :
    Db (DbState s × α × DbState s) := readSnapshot do
  let before ← DbState.load (s := s)
  let result ← Read.exec r
  let after ← DbState.load (s := s)
  return (before, result, after)

/-- Instrument `Txn.run` inside an admitted writer transaction. The inner
    executor savepoint has committed/rolled back before the final load, and
    writer admission prevents another connection changing the observed state.
    A fault is re-raised and the outer transaction rolls back. -/
def Txn.observe {s ε α} [IsSchema s] (p : {σ : Type} → Txn σ s ε α) :
    Db (DbState s × Except ε α × DbState s) := withTransaction do
  let before ← DbState.load (s := s)
  match ← Txn.run p with
  | .error fault => DbM.ofExcept (.error (.transport fault.message))
  | .ok result =>
      let after ← DbState.load (s := s)
      return (before, result, after)

/-- Declared trusted execution boundary: an observation is an actual successful
    `IO` transition of the named SQLite/FFI action, on Lean's opaque world token.
    There is no caller-supplied predicate and no correctness axiom/instance.
    Relating those opaque extern transitions to a physical SQLite engine is
    trusted, as is any use of Lean's `IO` semantics at a native boundary. -/
def ObservedIO {α : Type} (action : IO α) (result : α) : Prop :=
  ∃ before after : Void IO.RealWorld, action before = .ok result after

def Read.Observed {s α} [IsSchema s] (r : Read s α) (conn : Conn)
    (before : DbState s) (result : α) (after : DbState s) : Prop :=
  ObservedIO (Read.observe r conn).run (.ok (before, result, after))

def Txn.Observed {s ε α} [IsSchema s] (p : {σ : Type} → Txn σ s ε α) (conn : Conn)
    (before : DbState s) (result : Except ε α) (after : DbState s) : Prop :=
  ObservedIO (Txn.observe p conn).run (.ok (before, result, after))

/-- Substantive, conditional execution correspondence. No automatic instance is
    provided: SQLite/FFI correctness is assumed explicitly by consumers, while
    differential harnesses only test it. Equality includes typed failure
    constructors/payloads and every schema table and AUTOINCREMENT counter.
    Faulting, locked, failed-commit and failed-rollback executions cannot satisfy
    the successful observation premises. -/
class ExecutesAsMeaning (s : Type) [IsSchema s] : Prop where
  read_agrees : ∀ {α} (r : Read s α) (conn : Conn) (before after : DbState s) (result : α),
    before.WF → Read.Observed r conn before result after →
    result = Read.denote r before ∧ after = before ∧ after.WF
  txn_agrees : ∀ {ε α} (p : {σ : Type} → Txn σ s ε α) (conn : Conn)
    (before after : DbState s) (result : Except ε α),
    before.WF → Txn.Observed p conn before result after →
    (result, after) = Txn.denote (p (σ := Unit)) before ∧ after.WF
  rollback : ∀ {ε α} (p : {σ : Type} → Txn σ s ε α) (conn : Conn)
    (before after : DbState s) (error : ε),
    before.WF → Txn.Observed p conn before (.error error) after → after = before

/-- API carry-over must supply both correspondence and a concrete successful
    engine observation; neither a `DbFault` nor a marker is sufficient. -/
theorem Txn.observed_postcondition {s ε α} [IsSchema s] [ExecutesAsMeaning s]
    (p : {σ : Type} → Txn σ s ε α) (conn : Conn)
    (before after : DbState s) (result : Except ε α)
    (wf : before.WF) (observed : Txn.Observed p conn before result after)
    (post : Except ε α → DbState s → Prop)
    (pureFact : post (Txn.denote (p (σ := Unit)) before).1
      (Txn.denote (p (σ := Unit)) before).2) : post result after := by
  have agreement := (ExecutesAsMeaning.txn_agrees p conn before after result wf observed).1
  have resultEq : result = (Txn.denote (p (σ := Unit)) before).1 := congrArg Prod.fst agreement
  have stateEq : after = (Txn.denote (p (σ := Unit)) before).2 := congrArg Prod.snd agreement
  rw [resultEq, stateEq]
  exact pureFact

/-- Run a `Txn` on the writer connection under `BEGIN IMMEDIATE`. -/
def Runtime.Service.runTxn {s ε α} [IsSchema s] (svc : Runtime.Service)
    (p : {σ : Type} → Txn σ s ε α) : IO (Except DbFault (Except ε α)) := do
  match ← svc.withConnection fun conn => do
    if conn.readOnly then
      throw <| IO.userError "runTxn obtained a read-only connection"
    (Txn.run (s := s) (ε := ε) p conn).run
  with
  | .error e => return .error (Runtime.Service.faultOfRuntime e)
  | .ok (.error e) => return .error (DbFault.ofDbError e)
  | .ok (.ok r) => return r

end LeanDb
