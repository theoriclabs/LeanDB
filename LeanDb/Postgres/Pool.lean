import Std.Sync.Mutex
import Std.Sync.Semaphore
import LeanDb.Postgres.Conn

namespace LeanDb.Postgres

/-! # Bounded PostgreSQL connection pool

Backed by `Std.Semaphore` (bounded permits) and `Std.Mutex` (idle stack and
lifecycle state). On release, any closed, broken, poisoned, or non-idle
(`txDepth ≠ 0` or `txStatus ≠ .idle`) connection is evicted and closed rather
than returned to the pool.
-/

/-- Configuration for a bounded PostgreSQL connection pool. -/
structure PoolConfig where
  conn : ConnConfig
  maxConnections : Nat := 10
  minIdle : Nat := 0
  /-- Optional custom transport factory (e.g., mock transport or custom TLS wrapper).
      Defaults to `Transport.connect` (built-in TCP + PG `SSLRequest`/TLS). -/
  makeTransport : Option (ConnConfig → IO (Except PgError Transport)) := none
  /-- Longest wait for a free permit before `acquire` fails. `0` waits forever. -/
  acquireTimeoutMs : Nat := 30000
  /-- Probe an idle connection for server-side termination before reuse once it
      has been idle at least this long (`0` probes on every reuse). -/
  idleProbeAfterMs : Nat := 250
  /-- Released connections left inside a transaction (`T`/`E`) get a `ROLLBACK`
      and are reused only if that succeeds; otherwise they are discarded. -/
  rollbackDirtyOnRelease : Bool := true
  /-- Reconnect dedicated `LISTEN` connections after transport failures. -/
  listenReconnect : Bool := true
  /-- Reconnect attempts (with exponential backoff) before a subscription fails. -/
  listenMaxReconnectAttempts : Nat := 8
  /-- Initial and maximum reconnect backoff in milliseconds. -/
  listenBackoffMs : Nat := 100
  listenMaxBackoffMs : Nat := 5000

/-- Wire channel for an application channel. Schema-bound pools prefix the
    channel with `schema.` so two schemas on one server never cross-deliver. -/
def PoolConfig.scopedChannel (cfg : PoolConfig) (channel : String) : String :=
  match cfg.conn.schema with
  | some schema => s!"{schema}.{channel}"
  | none => channel

/-- Inverse of `scopedChannel` (`none` when the wire channel is foreign). -/
def PoolConfig.unscopedChannel? (cfg : PoolConfig) (wire : String) : Option String :=
  match cfg.conn.schema with
  | none => some wire
  | some schema =>
      let pre := s!"{schema}."
      if wire.startsWith pre then some (wire.drop pre.length).toString else none

/-- Exponential backoff with a cap: `base * 2^attempt`, at most `cap`. -/
def reconnectBackoffMs (base cap attempt : Nat) : Nat :=
  min cap (base * 2 ^ (min attempt 20))

def PoolConfig.ofUrl (url : String) (maxConnections : Nat := 10) (minIdle : Nat := 0) :
    Except PgError PoolConfig := do
  let conn ← ConnConfig.parseUrl url
  return { conn, maxConnections, minIdle }

private structure PoolState where
  /-- Idle connections with the monotonic time they were returned. -/
  idle : Array (Conn × Nat) := #[]
  closed : Bool := false
  activeCount : Nat := 0

/-- Bounded, thread-safe PostgreSQL connection pool. -/
structure Pool where
  config : PoolConfig
  private sem : Std.Semaphore
  private state : Std.Mutex PoolState
  private shutdown : IO.Promise Unit

private def openPoolConn (cfg : PoolConfig) : IO (Except PgError Conn) := do
  try
    match cfg.makeTransport with
    | none => Conn.connect cfg.conn
    | some mkTransport =>
        match ← mkTransport cfg.conn with
        | .error e => return .error e
        | .ok transport =>
            match ← Conn.connectWith cfg.conn transport with
            | .ok conn => return .ok conn
            | .error e =>
                try transport.close catch _ => pure ()
                return .error e
  catch e => return .error (.transport (toString e))

/-- Create a new bounded connection pool. Pre-warms `min cfg.minIdle cfg.maxConnections`
    idle connections if `minIdle > 0`. -/
def Pool.new (cfg : PoolConfig) : IO (Except PgError Pool) := do
  if cfg.maxConnections == 0 then
    return .error (.config "PoolConfig.maxConnections must be at least 1")
  let sem ← Std.Semaphore.new cfg.maxConnections
  let warmCount := min cfg.minIdle cfg.maxConnections
  let mut initialIdle : Array Conn := Array.mkEmpty warmCount
  for _ in [:warmCount] do
    match ← openPoolConn cfg with
    | .ok c => initialIdle := initialIdle.push c
    | .error e =>
        for opened in initialIdle do opened.close
        return .error e
  let now ← IO.monoMsNow
  let state ← Std.Mutex.new ({ idle := initialIdle.map (·, now) } : PoolState)
  let shutdown ← IO.Promise.new
  return .ok { config := cfg, sem, state, shutdown }

/-- Parse a PostgreSQL URL and create a bounded pool. -/
def Pool.newFromUrl (url : String) (maxConnections : Nat := 10) (minIdle : Nat := 0) :
    IO (Except PgError Pool) := do
  match PoolConfig.ofUrl url maxConnections minIdle with
  | .error e => return .error e
  | .ok cfg => Pool.new cfg

/-- Return `(idleCount, activeCount)` for diagnostics and testing. -/
def Pool.stats (pool : Pool) : IO (Nat × Nat) :=
  pool.state.atomically do
    let st ← MonadState.get
    return (st.idle.size, st.activeCount)

def Pool.isClosed (pool : Pool) : IO Bool :=
  pool.state.atomically do
    return (← MonadState.get).closed

/-- Open a dedicated standalone connection using this pool's configuration.
    The caller owns it, and it does not count toward the connection budget. -/
def Pool.openDedicated (pool : Pool) : IO (Except PgError Conn) := do
  if ← pool.isClosed then return .error (.closed "connection pool is closed")
  let result ← openPoolConn pool.config
  if let .ok conn := result then
    if ← pool.isClosed then
      conn.close
      return .error (.closed "connection pool closed while opening connection")
  return result

/-- Wait for a permit; `0` = granted, `1` = pool closed, `2` = timed out. A permit
    granted after we stopped waiting is handed straight back, so timeouts never
    leak capacity. -/
private def Pool.waitPermit (pool : Pool) : IO Nat := do
  let permit ← pool.sem.acquire
  let granted := permit.result?.map (fun r => if r.isSome then 0 else 1) (sync := true)
  let shut := pool.shutdown.result?.map (fun _ => 1) (sync := true)
  let timeoutMs := pool.config.acquireTimeoutMs
  let outcome ←
    if timeoutMs == 0 then
      IO.waitAny [granted, shut]
    else
      let timer ← Std.Internal.UV.Timer.mk (min timeoutMs UInt64.size.pred).toUInt64 false
      try
        let expiration ← timer.next
        IO.waitAny [granted, shut, expiration.result?.map (fun _ => 2) (sync := true)]
      finally
        timer.stop
  if outcome != 0 then
    let sem := pool.sem
    discard <| IO.mapTask (t := permit.result?) fun r =>
      if r.isSome then sem.release else pure ()
  return outcome

private def Pool.acquire (pool : Pool) : IO (Except PgError Conn) := do
  if ← pool.isClosed then return .error (.closed "connection pool is closed")
  unless ← pool.sem.tryAcquire do
    match ← pool.waitPermit with
    | 0 => pure ()
    | 2 => return .error (.transport
        s!"timed out after {pool.config.acquireTimeoutMs} ms waiting for a pooled PostgreSQL connection")
    | _ => return .error (.closed "connection pool is closed")
  let canProceed ← pool.state.atomically do
    let st ← MonadState.get
    if st.closed then
      return false
    else
      MonadState.set { st with activeCount := st.activeCount + 1 }
      return true
  if !canProceed then
    pool.sem.release
    return .error (.closed "connection pool is closed")
  -- Try to reuse a healthy idle connection (LIFO).
  let mut reused : Option Conn := none
  let mut keepChecking := true
  while keepChecking do
    let cand? ← pool.state.atomically do
      let st ← MonadState.get
      match st.idle.back? with
      | none => return none
      | some c =>
          MonadState.set { st with idle := st.idle.pop }
          return some c
    match cand? with
    | none =>
        keepChecking := false
    | some (c, idleSince) =>
        let idleFor := (← IO.monoMsNow) - idleSince
        let alive ←
          if !(← c.isHealthy) then pure false
          else if idleFor ≥ pool.config.idleProbeAfterMs then c.probeIdle
          else pure true
        if alive then
          reused := some c
          keepChecking := false
        else
          c.close
  if let some c := reused then
    return .ok c
  -- No healthy idle connection available; dial a fresh one.
  match ← openPoolConn pool.config with
  | .error e =>
      pool.state.atomically do
        let st ← MonadState.get
        MonadState.set { st with activeCount := st.activeCount - 1 }
      pool.sem.release
      return .error e
  | .ok c =>
      let closedMidConnect ← pool.state.atomically do
        let st ← MonadState.get
        if st.closed then
          MonadState.set { st with activeCount := st.activeCount - 1 }
          return true
        else
          return false
      if closedMidConnect then
        c.close
        pool.sem.release
        return .error (.closed "connection pool closed while opening connection")
      return .ok c

/-- Try to return a connection left inside a transaction to the idle state.
    Only an intact connection (open, unbroken, unpoisoned, no LeanDB-managed
    transaction frame) is rolled back; anything else stays unhealthy. -/
def Conn.rollbackIfDirty (conn : Conn) : IO Unit := do
  if (← conn.isClosed) || (← conn.broken.get) || (← conn.poisoned.get).isSome then return
  if (← conn.getTxDepth) != 0 || (← conn.getTxStatus) == .idle then return
  let result ← try conn.execSimple "ROLLBACK"
    catch e => pure (.error (.transport (toString e)))
  match result with
  | .ok _ => unless (← conn.getTxStatus) == .idle do conn.markBroken
  | .error _ => conn.markBroken

private def Pool.release (pool : Pool) (conn : Conn) : IO Unit := do
  if pool.config.rollbackDirtyOnRelease && !(← pool.isClosed) then
    conn.rollbackIfDirty
  let healthy ← conn.isHealthy
  let now ← IO.monoMsNow
  let shouldClose ← pool.state.atomically do
    let st ← MonadState.get
    let active := st.activeCount - 1
    if st.closed || !healthy then
      MonadState.set { st with activeCount := active }
      return true
    else
      MonadState.set { st with idle := st.idle.push (conn, now), activeCount := active }
      return false
  if shouldClose then
    conn.close
  pool.sem.release

/-- Borrow a connection from `pool`, run `act`, and return (or evict if
    unhealthy/poisoned/non-idle) the connection in a `finally` block. -/
def Pool.withConn (pool : Pool) (act : PgM α) : IO (Except PgError α) := do
  let conn ← match ← pool.acquire with
    | .ok c => pure c
    | .error e => return .error e
  let runAct : IO (Except PgError α) := do
    try
      PgM.run conn act
    catch e =>
      conn.markBroken
      return .error (.transport (toString e))
  try
    runAct
  finally
    pool.release conn

/-- Borrow a connection and run `act` inside `BEGIN READ ONLY … COMMIT`.
    Writes fail with SQLSTATE `25006` (`read_only_sql_transaction`). -/
def Pool.withReadOnlyConn (pool : Pool) (act : PgM α) : IO (Except PgError α) :=
  pool.withConn (withReadOnlyTransaction act)

/-- Borrow a connection and run `act` inside `BEGIN … COMMIT` (domain abort via `Tx`). -/
def Pool.transaction (pool : Pool) (act : PgM (LeanDb.Tx ε α)) :
    IO (Except PgError (Except ε α)) :=
  pool.withConn (LeanDb.Postgres.transaction act)

/-- Borrow a connection and run `act` inside `BEGIN … COMMIT`. -/
def Pool.withTransaction (pool : Pool) (act : PgM α) : IO (Except PgError α) :=
  pool.withConn (LeanDb.Postgres.withTransaction act)

/-- Borrow a connection and run `act` inside `BEGIN READ ONLY … COMMIT`
    (domain abort via `Tx`). -/
def Pool.readOnlyTransaction (pool : Pool) (act : PgM (LeanDb.Tx ε α)) :
    IO (Except PgError (Except ε α)) :=
  pool.withConn (LeanDb.Postgres.readOnlyTransaction act)

/-- Execute `act` on a pooled connection, retrying on transient PostgreSQL locking
    or serialization errors (`40001` `serialization_failure`, `40P01` `deadlock_detected`,
    `55P03` `lock_not_available`). Non-retryable errors return immediately. -/
def Pool.withRetry (pool : Pool) (maxAttempts : Nat := 3) (backoffMs : Nat := 10)
    (act : PgM α) : IO (Except PgError α) := do
  let attempts := max maxAttempts 1
  let mut lastErr : Option PgError := none
  for attempt in [:attempts] do
    match ← pool.withConn act with
    | .ok v => return .ok v
    | .error e =>
        lastErr := some e
        if !e.isRetryableLocking || attempt + 1 ≥ attempts then
          return .error e
        if backoffMs > 0 then
          IO.sleep ((backoffMs * (attempt + 1)).toUInt32)
  return .error (lastErr.getD (.transport "retry loop exhausted"))

/-- Borrow a connection and run `act` inside `BEGIN … COMMIT`, retrying on transient
    PostgreSQL locking or serialization failures (`40001`, `40P01`, `55P03`). -/
def Pool.withTransactionRetry (pool : Pool) (maxAttempts : Nat := 3) (backoffMs : Nat := 10)
    (act : PgM α) : IO (Except PgError α) :=
  pool.withRetry maxAttempts backoffMs (LeanDb.Postgres.withTransaction act)

/-- Close the pool and all currently idle connections. Any currently checked-out
    connections are closed automatically when returned. Idempotent. -/
def Pool.close (pool : Pool) : IO Unit := do
  let toClose ← pool.state.atomically do
    let st ← MonadState.get
    MonadState.set { st with closed := true, idle := #[] }
    return st.idle
  pool.shutdown.resolve ()
  for (c, _) in toClose do
    c.close

end LeanDb.Postgres
