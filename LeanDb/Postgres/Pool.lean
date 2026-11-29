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

def PoolConfig.ofUrl (url : String) (maxConnections : Nat := 10) (minIdle : Nat := 0) :
    Except PgError PoolConfig := do
  let conn ← ConnConfig.parseUrl url
  return { conn, maxConnections, minIdle }

private structure PoolState where
  idle : Array Conn := #[]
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
  let state ← Std.Mutex.new ({ idle := initialIdle } : PoolState)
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

private def Pool.acquire (pool : Pool) : IO (Except PgError Conn) := do
  if ← pool.isClosed then return .error (.closed "connection pool is closed")
  unless ← pool.sem.tryAcquire do
    let permit ← pool.sem.acquire
    let acquired ← IO.waitAny [
      permit.result?.map Option.isSome (sync := true),
      pool.shutdown.result?.map (fun _ => false) (sync := true)
    ]
    unless acquired do return .error (.closed "connection pool is closed")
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
    | some c =>
        if ← c.isHealthy then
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

private def Pool.release (pool : Pool) (conn : Conn) : IO Unit := do
  let healthy ← conn.isHealthy
  let shouldClose ← pool.state.atomically do
    let st ← MonadState.get
    let active := st.activeCount - 1
    if st.closed || !healthy then
      MonadState.set { st with activeCount := active }
      return true
    else
      MonadState.set { st with idle := st.idle.push conn, activeCount := active }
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
  for c in toClose do
    c.close

end LeanDb.Postgres
