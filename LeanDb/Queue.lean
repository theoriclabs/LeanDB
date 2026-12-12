import LeanDb.Database

/-! # `LeanDb.Queue` — Event-Driven Work Queue Built on `Tx S` + `db.subscribe` (~65 LOC)

Zero dedicated SQL engine code, zero polling while idle:
- `Queue.claimNext`: transactional CAS claim of the first matching row from any `ScanPlan`.
- `Queue.awaitClaim`: subscribes to `TableMask.singleton t.name` BEFORE attempting `claimNext`,
  and sleeps on `Subscription.recvTimeout` (`0` SQL queries while idle) until a commit arrives!
-/

namespace LeanDb.Queue

/-- Atomically claim the first matching row from `plan` via optimistic CAS `Tx.update`.
    Returns `some claimedRow` on success, `none` if no matching row exists or CAS raced. -/
def claimNext [Fact V] {t : Table V} {S : Schema} [h : HasTableInst t S]
    (plan : ScanPlan t) (claimFn : Row V → V) : Tx S (Option (Row V)) := do
  match ← Tx.query (plan.limit 1 |>.first) with
  | none => return none
  | some row =>
    match ← Tx.update t h.witness row.id row.rev (claimFn row) with
    | .ok claimed => return some claimed
    | .error _ => return none

/-- Claim the next available job, or block event-driven on `db.subscribe` until a matching
    row is inserted/updated or `timeoutMs` elapses. Performs **0 SQL queries while idle**. -/
def awaitClaim [Fact V] {t : Table V} {S : Schema} [h : HasTableInst t S]
    (db : Database S) (plan : ScanPlan t) (claimFn : Row V → V)
    (timeoutMs : Nat := 30000) : IO (Except DbError (Option (Row V))) := do
  -- Subscribe BEFORE checking so no insert between check and wait can be missed!
  let sub ← db.subscribe (TableMask.singleton t.name)
  try
    let startMs ← IO.monoMsNow
    let rec loop (fuel : Nat) : IO (Except DbError (Option (Row V))) := do
      match fuel with
      | 0 => return .ok none
      | f + 1 =>
        -- Try to claim (retry immediately if a concurrent worker raced our CAS)
        match ← db.tx (claimNext plan claimFn) with
        | .error e => return .error e
        | .ok (some row) => return .ok (some row)
        | .ok none =>
          -- Check if another row is still available right now (CAS race vs truly empty)
          match ← db.query (plan.limit 1 |>.existsAny) with
          | .error e => return .error e
          | .ok true => loop f
          | .ok false =>
            let elapsed := (← IO.monoMsNow) - startMs
            if elapsed ≥ timeoutMs then return .ok none
            let remaining := timeoutMs - elapsed
            match ← sub.recvTimeout remaining with
            | none => return .ok none
            | some _ => loop f
    loop 10000
  finally
    sub.close

end LeanDb.Queue
