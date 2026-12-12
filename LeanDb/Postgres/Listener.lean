import LeanDb.PubSub
import LeanDb.Postgres.Pool

/-! # PostgreSQL `LISTEN / NOTIFY` → `LeanDb.PubSub` Bridge (`Law 5` — Zero Polling)

Maintains a dedicated background connection issuing `LISTEN` on the commit notification
channel. Whenever any transaction (local or external node!) commits and emits `pg_notify`,
the listener immediately publishes the affected `TableMask` onto `LeanDb.PubSub` so
`db.awaitClaim` and live subscribers wake in milliseconds with 0 idle SQL queries.
-/

namespace LeanDb.Postgres

open LeanDb

def quotePgIdent (s : String) : String :=
  "\"" ++ s.replace "\"" "\"\"" ++ "\""

/-- Background `LISTEN` bridge forwarding Postgres `NOTIFY` commit events into `LeanDb.PubSub`. -/
structure CommitListener where
  channel : String
  close   : IO Unit

namespace CommitListener

private def decodeMaskPayload (payload : String) : TableMask :=
  if payload.isEmpty then TableMask.empty
  else TableMask.ofList ((payload.splitOn ",").filter (!·.isEmpty))

private def receiveLoop (conn : Conn) (ps : PubSub) (closed : IO.Ref Bool) : IO Unit := do
  while !(← closed.get) && !(← IO.checkCanceled) do
    match ← conn.waitNotificationTimeout 500 with
    | .ok (some n) =>
      let mask := decodeMaskPayload n.payload
      if !mask.isEmpty then
        discard <| ps.publish mask
    | .ok none => pure ()
    | .error _ => break

/-- Open a dedicated Postgres connection, issue `LISTEN`, and bridge notifications into `ps`. -/
def start (pool : Pool) (ps : PubSub) (baseChannel : String := "leandb_commits") :
    IO (Except PgError CommitListener) := do
  let wireChannel := pool.config.scopedChannel baseChannel
  let conn ← match ← pool.openDedicated with
    | .ok c => pure c
    | .error e => return .error e
  match ← conn.execSimple s!"LISTEN {quotePgIdent wireChannel}" with
  | .error e =>
    conn.close
    return .error e
  | .ok _ => pure ()
  let closed ← IO.mkRef false
  let task ← IO.asTask (prio := .dedicated) do
    try
      receiveLoop conn ps closed
    finally
      conn.close
  return .ok {
    channel := wireChannel
    close := do
      closed.set true
      discard <| IO.wait task
  }

end CommitListener
end LeanDb.Postgres
