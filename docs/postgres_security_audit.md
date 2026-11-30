# LeanDB PostgreSQL driver security audit (THE-283)

Scope: `LeanDb/Postgres/*.lean` and `packages/leandb-pg-tls/bindings/leandb_pg_tls.c`
(the native OpenSSL/LibreSSL binding). Baseline: `7f971d2` (LeanDB 0.10.1).
Branch: `feat/the-283-pg-hardening`.

Fix commits:

- `be73298`: driver hardening and schema-bound sessions
- `2275039`: offline tests (`TestsPostgres/Hardening.lean`)
- `d60d05a`: live tests (`TestsPostgres/MultiSchema.lean`)

Severity scale: **High** = exploitable by a network peer or a hostile config value
with a real security effect. **Medium** = availability, correctness or
defence-in-depth issue. **Low** = hygiene.

## Findings

| ID | File:line (after fix) | Sev | Finding | Fix | Test |
|----|------|-----|---------|-----|------|
| PG-01 | `Pool.lean:141` `Pool.waitPermit` | Medium | `Pool.acquire` waited forever for a permit. A leaked connection or a slow query could hang every caller with no error. | `PoolConfig.acquireTimeoutMs` (default 30 s, `0` = unbounded) uses a libuv timer. A permit granted after the timeout is released straight away through `IO.mapTask`, so timeouts never leak pool capacity. | `Hardening.runPool` case 5: a nested acquire times out after ≥150 ms, then the pool still serves work. |
| PG-02 | `Pool.lean:232` `Conn.rollbackIfDirty`, `Pool.release` | Medium | A connection returned inside a transaction (`T`/`E`) was closed rather than reused. That was safe but wasteful, and no `ROLLBACK` was ever attempted. | On release, an intact connection with no LeanDB-managed transaction frame gets `ROLLBACK`. It is reused only if `ReadyForQuery` reports `I`; otherwise it is marked broken and discarded. Controlled by `rollbackDirtyOnRelease`. | `Hardening.runPool` cases 1–3; live `MultiSchema` "dirty release". |
| PG-03 | `Conn.lean:731` `Conn.probeIdle`; `Pool.acquire` | Medium | An idle pooled connection killed on the server (`pg_terminate_backend`, `idle_session_timeout`, failover) was handed out. The next query failed with a transport error. | Before reuse, a connection idle for at least `idleProbeAfterMs` (default 250 ms) is polled for readability. An idle session has nothing to send, so pending bytes (the FATAL `57P01`) or EOF means the connection is evicted and a fresh one is dialed. | `Hardening.runPool` case 4; live `MultiSchema` "severed backend" (`pg_terminate_backend`, new PID, accounting intact). |
| PG-04 | `Listener.lean:46` `superviseListener` | Medium | A dedicated `LISTEN` connection that dropped failed the subscription permanently. | Bounded exponential backoff (`listenBackoffMs`·2ⁿ capped at `listenMaxBackoffMs`, at most `listenMaxReconnectAttempts` attempts). Each attempt opens a fresh dedicated connection, which re-applies the schema and read-only startup options, and re-issues `LISTEN`. Sleeps are sliced so `close` stays prompt. | `Hardening.runSchemaSql` (backoff curve); live `MultiSchema` "listener reconnect" (terminate the LISTEN backend, delivery resumes). |
| PG-05 | `Wire.lean:452` `decodeFrameHeader` | Low | Frame-length validation was inlined: lengths below 4 and above 64 MiB were rejected, but negative lengths were not reported distinctly, the cap was hard-coded, and the check could not be tested on its own. | A pure `decodeFrameHeader` rejects lengths that are negative (high bit set), below 4, or above `min(maxMessageBytes, 1 GiB-1)` before any payload is buffered. `ConnConfig.maxMessageBytes` sets the cap (default 64 MiB). The payload buffer is built from received chunks, never preallocated from the header. | `Hardening.runFraming`: 0, 3, `0x80000000`, `0xFFFFFFFF`, >1 GiB, >cap, and short headers. The reader stops after the hostile header (`recv` count = 1). |
| PG-06 | `Wire.lean:469` `checkFrontendSize`; `Conn.execSimple`/`queryRaw` | Medium | Outbound frames computed `(body.size + 4).toUInt32` with no bound. A body over 4 GiB would wrap the length prefix and desync the stream, so later bytes would be parsed by the server as new protocol messages (a smuggling primitive). | Query text and Bind payloads are size-checked against the 1 GiB protocol limit before encoding, with a `PgError.config` error. | `Hardening.runFraming` (`checkFrontendSize`). |
| PG-07 | `Tls.lean:26` `tlsVerifyModeFor` | Medium | `sslmode=require` with an explicit `sslrootcert` skipped chain verification. libpq verifies the chain in that case (like `verify-ca`), so users migrating from libpq lost verification silently. | `require` + `sslrootcert=<file>` → `verify-ca`. | `Hardening.runTlsPolicy`. |
| PG-08 | `Tls.lean:26` `tlsVerifyModeFor` | Medium | `sslrootcert=system` was accepted with `require`/`verify-ca`. Any public CA could then vouch for an attacker's certificate. | Rejected with a config error unless `verify-full`, matching libpq 16. | `Hardening.runTlsPolicy`. |
| PG-09 | `leandb_pg_tls.c:534` | Medium | `verify-full` hostname checks allowed OpenSSL's default partial-label wildcards (`db*.example.com`). | `X509_VERIFY_PARAM_set_hostflags(X509_CHECK_FLAG_NO_PARTIAL_WILDCARDS)` is set before `SSL_set1_host`. The symbol is required, so the binding fails closed on libraries that lack it. | Existing `Tls.runLiveMockTls` (wrong-host and wrong-CA rejection) still passes. Partial-wildcard certificates are not generated in tests (residual). |
| PG-10 | `leandb_pg_tls.c:523` | Low | The `SSL_set_tlsext_host_name` result was ignored. | Checked; failure aborts handle creation. SNI is still never sent for IP literals (`inet_pton` gate). | `Hardening.runTlsPolicy` (`tlsSniHost?` mirrors the C decision). |
| PG-11 | `leandb_pg_tls.c:349` `fatal_err`; `leandb_pg_tls_shutdown` | Medium | After `SSL_ERROR_SSL`/`SSL_ERROR_SYSCALL` the session could still be read, written, peeked, or `SSL_shutdown`. OpenSSL forbids this and it can produce undefined behaviour or confusing secondary errors. | A `fatal` flag is set on every fatal path, including certificate-verification failures. read/write/peek/handshake then fail fast, and shutdown is skipped. | Existing TLS verification-failure tests exercise the fatal handshake path. |
| PG-12 | `leandb_pg_tls.c:345` `format_openssl_err` | Low | Only the first `ERR_get_error` entry was consumed. The rest stayed on the worker thread's error queue and could be attributed to a later, unrelated OpenSSL call on that thread. | The queue is drained after formatting and after `SSL_shutdown`. | Code review only. |
| PG-13 | `Transport.lean:105` `quoteIdentChecked`; `Conn.lean:111` `buildStartupParams` | Medium | There was no validated identifier quoting for schema names used in session setup. | Identifiers are validated (non-empty, no NUL, ≤ 63 UTF-8 bytes), then wrapped in double quotes with embedded quotes doubled. The startup `options` value is backslash-escaped, so a hostile name cannot add another `-c` switch. | `Hardening.runSchemaSql`: injection strings, NUL, 63/64 bytes, multibyte, and hostile `x -c role=admin`. |
| PG-14 | `Conn.lean:312` `bindSessionSchema` | High (with the new feature) | `search_path` silently skips missing schemas. A schema-bound pool whose schema was absent would have run migrations into `public`. | After startup, `current_schema()` must equal the configured schema. Otherwise a read-write pool runs `CREATE SCHEMA IF NOT EXISTS` and checks again; a read-only pool (or one with `createSchema := false`) fails to connect. | Live `MultiSchema`: a read-only pool on a missing schema is refused, and no `_leandb_meta` appears in `public`. |

### Reviewed with no defect found

- **`Crypto.lean`**: the SCRAM nonce comes from `IO.getRandomBytes` (OS CSPRNG). `ServerSignature` is compared with `constantTimeEq`.
  - `r=` must strictly extend the client nonce.
  - `s=` must be strict, padded, non-empty base64.
  - `i=` must be 1–1,000,000, which bounds PBKDF2 CPU use.
  - `m=` and duplicate attributes are rejected, and `e=` is surfaced as an auth error.
  - The RFC 7677 test vector is now pinned in `Hardening.runScram`, together with 15 malformed-input cases.
- **`Conn.lean` handshake**:
  - NUL is rejected in startup keys, values and the password.
  - Cleartext passwords require explicit opt-in.
  - A skipped SCRAM final step is rejected.
  - `ReadyForQuery` must be idle and authenticated.
  - Fatal `ErrorResponse`, column-count mismatches, binary columns and unknown tags mark the connection broken.
- **`Transport.lean`**:
  - Connect, DNS and TCP share one deadline (`connectTimeoutMs`).
  - libuv handles `EINTR`/`EAGAIN` and short writes.
  - `Transport.tcp` refuses plaintext to non-local hosts unless `sslmode=disable`.
  - `require`/`verify-*` never downgrade.
- **`Schema`, `Migrate`, `Operations`, `Interpreter`, `Value`**:
  - Every identifier goes through `quoteIdent`, which doubles embedded `"`, and is validated by `Schema.validate` (non-empty, no NUL, ≤ 63 bytes).
  - Values are bound parameters.
  - `pinSchema` uses `quote_ident($1)` server-side.
  - Advisory locks are keyed by schema name.

## Multi-schema API (benchmarks read-only + app read-write)

New `ConnConfig` fields:

| Field | Default | Behaviour |
|---|---|---|
| `schema : Option String` | `none` | Quoted and placed first in `search_path` through startup `options`, so every reconnect re-applies it. Migrations and LeanDB metadata (`_leandb_meta`, `_leandb_entity_revisions`) live in this schema. LISTEN/NOTIFY channels are prefixed `schema.`. |
| `readOnly : Bool` | `false` | Starts every session with `default_transaction_read_only = on`. |
| `createSchema : Bool` | `true` | Allows `CREATE SCHEMA IF NOT EXISTS` on connect. It never runs when `readOnly` is set. |
| `maxMessageBytes : Nat` | 64 MiB | Cap on backend messages. |

The same options are available as URL parameters: `?schema=app&read_only=true`.

New `PoolConfig` fields: `acquireTimeoutMs`, `idleProbeAfterMs`, `rollbackDirtyOnRelease`,
`listenReconnect`, `listenMaxReconnectAttempts`, `listenBackoffMs`, `listenMaxBackoffMs`.
New public helpers: `quoteIdentChecked`, `qualifyChecked`, `validateIdentifier`,
`ConnConfig.schemaSearchPath?`, `Pool.publish`, `PoolConfig.scopedChannel`,
`Conn.probeIdle`, `Conn.rollbackIfDirty`, `decodeFrameHeader`, `tlsVerifyModeFor`,
`tlsSniHost?`. All additions have defaults, so existing callers are unchanged.

```lean
open LeanDb.Postgres

def openPools (url : String) : IO (Pool × Pool) := do
  let base ← IO.ofExcept ((ConnConfig.parseUrl url).mapError (·.message))
  -- Shared, read-only benchmark corpus.
  let bench ← IO.ofExcept ((← Pool.new
    { conn := { base with schema := some "benchmarks", readOnly := true } }).mapError (·.message))
  -- Application state; schema created on first connect.
  let app ← IO.ofExcept ((← Pool.new
    { conn := { base with schema := some "app" }, acquireTimeoutMs := 5000 }).mapError (·.message))
  return (bench, app)

-- app.withConn (verify specs)            -- migrates "app"."…" + "app"._leandb_meta
-- bench.withConn (query "SELECT …")      -- resolves "benchmarks"."…"; writes fail with 25006
-- app.listen "events" / app.publish "events" …   -- wire channel "app.events"
```

Equivalent URLs:

```
postgres://user:pw@host/db?sslmode=verify-full&schema=benchmarks&read_only=true
postgres://user:pw@host/db?sslmode=verify-full&schema=app
```

The default `search_path` is `"<schema>", public`. Set `searchPath := some "ext"` to replace
`public` with another schema. Invalidation feeds keep using the shared transport channel
and filter on the schema in the payload, as before.

## Residual risks

1. **`readOnly` is a guard, not an authorization boundary.** A session can run
   `SET default_transaction_read_only = off` or `BEGIN READ WRITE`. Enforce real
   isolation with a role that only has `USAGE`/`SELECT` on `benchmarks`.
2. **Notifications sent while a listener is reconnecting are lost.** This is inherent
   to PostgreSQL `LISTEN`. Consumers of invalidation feeds should resync after a reconnect.
3. **No SASLprep of passwords.** Non-ASCII passwords that need normalization may fail
   SCRAM. libpq has the same fallback when SASLprep fails. `channel_binding=require`
   (SCRAM-SHA-256-PLUS) is not supported.
4. **Partial-wildcard rejection has no certificate-based test.** No certificate with a
   partial wildcard is generated, so PG-09 is covered by code review and the existing
   hostname-mismatch test only.
5. **`tlsSniHost?` mirrors the C `inet_pton` decision but does not drive it.** The two
   could drift; the C side is authoritative.
6. **The idle probe has two limits.** It uses a 1 ms readability poll and only runs after
   `idleProbeAfterMs`. A connection killed within that window, or a silent network
   partition with no FIN or RST, is still detected only by the failing query. That query
   marks the connection broken and evicts it. Use `Pool.withRetry` for idempotent work.
7. **The default inbound cap of 64 MiB rejects larger rows** (for example big `bytea`
   values). Raise `maxMessageBytes` (clamped to 1 GiB) when needed.
8. **Notification channel length.** Schema-prefixed channels must fit 63 bytes. Longer
   ones are refused with a config error rather than truncated.
