namespace LeanDb

/-- What a transaction body decided: commit with `v`, or abort with the
    domain value `e` (rolled back, returned to the caller — not thrown). -/
inductive Tx (ε α : Type) where
  | commit (v : α)
  | abort (e : ε)
  deriving Repr

/-- Backend-neutral handle for the shared transaction state machine:
    tracks nesting depth and poison state, runs transaction-control SQL
    (`beginSql` at depth 0, `_leandb_tx_<d>` savepoints when nested),
    and lifts rollback failures into the backend's poisoned error. -/
structure TxHandle (E : Type) where
  beginSql : String
  txDepth : IO.Ref Nat
  poisoned : IO.Ref (Option String)
  execSql : String → IO (Except E Unit)
  mkPoisoned : String → E
  errMessage : E → String
  hostError : IO.Error → E

/-- Shared transaction state machine used by both SQLite and PostgreSQL.
    Depth 0 issues `h.beginSql` / `COMMIT` / `ROLLBACK`; depth > 0 issues
    `SAVEPOINT _leandb_tx_<d>` / `RELEASE SAVEPOINT` / `ROLLBACK TO SAVEPOINT`.
    A rollback that itself fails marks `h.poisoned` and returns `h.mkPoisoned`
    so every subsequent verb is refused until reopen. -/
def runTxWith (h : TxHandle E) (act : IO (Except E (Tx ε α))) :
    IO (Except E (Except ε α)) := do
  match ← h.poisoned.get with
  | some why => return .error (h.mkPoisoned why)
  | none =>
  let depth ← h.txDepth.get
  let savepoint := s!"_leandb_tx_{depth}"
  match ← (if depth == 0 then h.execSql h.beginSql
           else h.execSql s!"SAVEPOINT {savepoint}") with
  | .error e => return .error e
  | .ok () =>
  h.txDepth.set (depth + 1)
  -- Roll the innermost scope back. Returns `some e` when the rollback
  -- itself failed: the transaction state is then unknown, so the
  -- connection is poisoned and refuses every later verb (#72's contract).
  let undo : IO (Option E) := do
    let r ←
      if depth == 0 then h.execSql "ROLLBACK"
      else
        match ← h.execSql s!"ROLLBACK TO SAVEPOINT {savepoint}" with
        | .error e => pure (.error e)
        | .ok () => h.execSql s!"RELEASE SAVEPOINT {savepoint}"
    match r with
    | .ok () => return none
    | .error re =>
        let why := s!"rollback of {if depth == 0 then "transaction" else savepoint} \
failed: {h.errMessage re}"
        h.poisoned.set (some why)
        return some (h.mkPoisoned why)
  let finish (r : Except E (Tx ε α)) : IO (Except E (Except ε α)) := do
    h.txDepth.set depth
    match r with
    | .ok (.commit v) =>
        let sealed' ←
          if depth == 0 then h.execSql "COMMIT"
          else h.execSql s!"RELEASE SAVEPOINT {savepoint}"
        match sealed' with
        | .ok () => return .ok (.ok v)
        | .error e =>
            match ← undo with
            | some pe => return .error pe
            | none => return .error e
    | .ok (.abort e) =>
        match ← undo with
        | some pe => return .error pe
        | none => return .ok (.error e)
    | .error e =>
        match ← undo with
        | some pe => return .error pe
        | none => return .error e
  let r ← try act catch e => pure (.error (h.hostError e))
  finish r

end LeanDb
