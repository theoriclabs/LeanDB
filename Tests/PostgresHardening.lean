import LeanDb.Postgres.Listener
import LeanDb.Postgres.Tls
import LeanDb.Postgres.Crypto

/-! # PostgreSQL offline hardening tests

Run without a PostgreSQL server: frame bounds, SCRAM parsing, sslmode/SNI
decisions, schema identifier quoting, and pool release/eviction through
scripted transports. -/

namespace Tests.PostgresHardening

open LeanDb.Postgres

private def check (pass : Bool) (message : String) : IO Unit :=
  unless pass do throw (IO.userError message)

private def expect [ToString ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error err => throw (IO.userError (toString err))

/-- Compare successful results only; any error compares unequal. -/
private instance [BEq α] : BEq (Except PgError α) where
  beq
    | .ok a, .ok b => a == b
    | _, _ => false

private def rejects (result : Except ε α) (message : String) : IO Unit :=
  check (result matches .error _) message

/-- Same contract as `Tests.PostgresTls.scriptedTransport`, plus a recv counter. -/
private def scriptedTransport (chunks : List (Option ByteArray)) :
    IO (Transport × IO.Ref (Array ByteArray) × IO.Ref Nat) := do
  let pending ← IO.mkRef chunks
  let writes ← IO.mkRef #[]
  let recvs ← IO.mkRef 0
  let ready : IO (Except PgError Bool) := do
    pending.modifyGet fun
      | none :: tail => (.ok false, tail)
      | [] => (.ok false, [])
      | chunks => (.ok true, chunks)
  let transport : Transport := {
    send := fun data => do
      writes.modify (·.push data)
      return .ok ()
    recv := fun _ => do
      recvs.modify (· + 1)
      pending.modifyGet fun
        | head :: tail => (.ok head, tail)
        | [] => (.ok none, [])
    waitReadable := ready
    waitReadableTimeout := fun _ => ready
    cancelRecv := pure ()
    close := pure ()
  }
  return (transport, writes, recvs)

private def u32 (v : Nat) : ByteArray :=
  ⟨#[(v >>> 24).toUInt8, (v >>> 16).toUInt8, (v >>> 8).toUInt8, v.toUInt8]⟩

private def frame (tag : Char) (body : ByteArray) : ByteArray :=
  (ByteArray.empty.push tag.toNat.toUInt8) ++ u32 (body.size + 4) ++ body

private def cstr (s : String) : ByteArray := s.toUTF8.push 0

private def startupOk : ByteArray :=
  frame 'R' (u32 0) ++ frame 'Z' ⟨#['I'.toNat.toUInt8]⟩

private def commandDone (tag : String) (status : Char) : ByteArray :=
  frame 'C' (cstr tag) ++ frame 'Z' ⟨#[status.toNat.toUInt8]⟩

private def fatalTerminated : ByteArray :=
  frame 'E' (cstr "SFATAL" ++ cstr "C57P01" ++
    cstr "Mterminating connection due to administrator command" |>.push 0)

-- ---------------------------------------------------------------------------
-- Frame bounds
-- ---------------------------------------------------------------------------

private def hdr (tag : Char) (len : Nat) : ByteArray :=
  (ByteArray.empty.push tag.toNat.toUInt8) ++ u32 len

private def runFraming : IO Unit := do
  rejects (decodeFrameHeader (hdr 'D' 0)) "frame length 0 accepted"
  rejects (decodeFrameHeader (hdr 'D' 3)) "frame length 3 accepted"
  rejects (decodeFrameHeader (hdr 'D' 0x80000000)) "negative frame length accepted"
  rejects (decodeFrameHeader (hdr 'D' 0xFFFFFFFF)) "frame length -1 accepted"
  rejects (decodeFrameHeader (hdr 'D' 0x7FFFFFFF) 0xFFFFFFFFFF) "frame above 1 GiB accepted"
  rejects (decodeFrameHeader (hdr 'D' (64 * 1024 * 1024 + 1))) "frame above default cap accepted"
  rejects (decodeFrameHeader (hdr 'D' 1000) 999) "frame above configured cap accepted"
  rejects (decodeFrameHeader ⟨#[0x44, 0, 0]⟩) "short header accepted"
  let (tag, n) ← expect (decodeFrameHeader (hdr 'Z' 5))
  check (tag == 'Z'.toNat.toUInt8 && n == 1) "valid header decoded wrongly"
  let (_, empty) ← expect (decodeFrameHeader (hdr 'I' 4))
  check (empty == 0) "length 4 frame must have an empty payload"
  -- A hostile header must fail before the reader tries to buffer the payload.
  let (t, _, recvs) ← scriptedTransport [some (hdr 'D' 0x7FFFFFF0)]
  let wire ← WireConn.new t
  match ← wire.readMessage with
  | .error (.protocol _) => pure ()
  | other => throw (IO.userError s!"huge frame not rejected as protocol error: {repr (other.toOption.isSome)}")
  check ((← recvs.get) == 1) "reader kept reading after an oversized frame header"
  rejects (checkFrontendSize (0x3FFFFFFF + 1)) "outbound message above 1 GiB accepted"
  discard <| expect (checkFrontendSize 1024)

-- ---------------------------------------------------------------------------
-- SCRAM-SHA-256
-- ---------------------------------------------------------------------------

private def runScram : IO Unit := do
  -- RFC 7677 §3 test vector.
  let (st, first) := Crypto.scramClientFirst "user" "pencil" "rOprNGfwEbeRWgbNEkqO"
  check (first == "n,,n=user,r=rOprNGfwEbeRWgbNEkqO") "client-first mismatch"
  let serverFirst := "r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=4096"
  let (fin, clientFinal) ← expect (Crypto.scramClientFinal st serverFirst)
  check (clientFinal == "c=biws,r=rOprNGfwEbeRWgbNEkqO%hvYDpWUa2RaTCAfuxFIlj)hNlF$k0,p=dHzbZapWIk4jUhN+Ute9ytag9zjfMHgsqmmiz7AndVQ=")
    "client-final proof mismatch with RFC 7677"
  discard <| expect (Crypto.scramVerifyServerFinal fin "v=6rriTRBi23WpRR/wtup+mMhUZUn/dB5nLTJRsjl95G4=")
  -- Server-final failures.
  rejects (Crypto.scramVerifyServerFinal fin "v=AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=") "wrong server signature accepted"
  rejects (Crypto.scramVerifyServerFinal fin "v=6rriTRBi23WpRR/wtup+mMhUZUn/dB5nLTJRsjl95G4") "unpadded signature accepted"
  rejects (Crypto.scramVerifyServerFinal fin "v=") "empty signature accepted"
  rejects (Crypto.scramVerifyServerFinal fin "e=invalid-proof") "server e= error accepted"
  rejects (Crypto.scramVerifyServerFinal fin "") "empty server-final accepted"
  -- Server-first failures.
  let bad := fun (msg : String) => Crypto.scramClientFinal st msg
  rejects (bad "r=XXXXNGfwEbeRWgbNEkqOabc,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=4096") "foreign nonce accepted"
  rejects (bad "r=rOprNGfwEbeRWgbNEkqO,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=4096") "unextended nonce accepted"
  rejects (bad "r=rOprNGfwEbeRWgbNEkqOx,s=!!!!,i=4096") "invalid base64 salt accepted"
  rejects (bad "r=rOprNGfwEbeRWgbNEkqOx,s=,i=4096") "empty salt accepted"
  rejects (bad "r=rOprNGfwEbeRWgbNEkqOx,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=0") "zero iterations accepted"
  rejects (bad "r=rOprNGfwEbeRWgbNEkqOx,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=99999999999") "huge iterations accepted"
  rejects (bad "r=rOprNGfwEbeRWgbNEkqOx,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=-1") "negative iterations accepted"
  rejects (bad "r=rOprNGfwEbeRWgbNEkqOx,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=abc") "non-numeric iterations accepted"
  rejects (bad "m=ext,r=rOprNGfwEbeRWgbNEkqOx,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=4096") "mandatory extension accepted"
  rejects (bad "r=rOprNGfwEbeRWgbNEkqOx,s=W22ZaJ0SNY7soEsUEjb6gQ==") "missing iterations accepted"
  rejects (bad "r=rOprNGfwEbeRWgbNEkqOx,r=rOprNGfwEbeRWgbNEkqOy,s=W22ZaJ0SNY7soEsUEjb6gQ==,i=1") "duplicate attribute accepted"
  rejects (bad "e=other-error") "server-first e= accepted"
  -- Constant-time comparison semantics.
  check (Crypto.constantTimeEq ⟨#[1, 2, 3]⟩ ⟨#[1, 2, 3]⟩) "constantTimeEq equal"
  check (!Crypto.constantTimeEq ⟨#[1, 2, 3]⟩ ⟨#[1, 2, 4]⟩) "constantTimeEq last byte"
  check (!Crypto.constantTimeEq ⟨#[0, 2, 3]⟩ ⟨#[1, 2, 3]⟩) "constantTimeEq first byte"
  check (!Crypto.constantTimeEq ⟨#[1, 2]⟩ ⟨#[1, 2, 3]⟩) "constantTimeEq length"
  check (Crypto.constantTimeEq ByteArray.empty ByteArray.empty) "constantTimeEq empty"
  -- CSPRNG nonce: 18 random bytes, base64, never repeated.
  let n1 ← Crypto.generateScramNonce
  let n2 ← Crypto.generateScramNonce
  check (n1.length == 24 && n2.length == 24 && n1 != n2) "SCRAM nonces must be 24 chars and unique"
  check (!(n1.contains ',')) "SCRAM nonce must not contain ','"

-- ---------------------------------------------------------------------------
-- TLS policy
-- ---------------------------------------------------------------------------

private def runTlsPolicy : IO Unit := do
  let mode (m : SslMode) (root : Option String := none) :=
    tlsVerifyModeFor { sslMode := m, sslRootCert := root }
  check ((mode .verifyFull) == .ok .full) "verify-full must check host"
  check ((mode .verifyCa) == .ok .ca) "verify-ca must check chain"
  check ((mode .require) == .ok .none) "require without root cert encrypts only"
  check ((mode .require (some "/tmp/ca.pem")) == .ok .ca) "require + sslrootcert must behave as verify-ca"
  check ((mode .prefer) == .ok .none) "prefer encrypts only"
  rejects (mode .require (some "system")) "sslrootcert=system with require accepted"
  rejects (mode .verifyCa (some "system")) "sslrootcert=system with verify-ca accepted"
  check ((mode .verifyFull (some "system")) == .ok .full) "sslrootcert=system with verify-full"
  check (tlsSniHost? "db.example.com" == some "db.example.com") "DNS host must be SNI"
  check (tlsSniHost? "127.0.0.1" == none) "IPv4 literal must not be SNI"
  check (tlsSniHost? "::1" == none) "IPv6 literal must not be SNI"
  check (tlsSniHost? "[2001:db8::1]" == none) "bracketed IPv6 literal must not be SNI"
  check (tlsSniHost? "" == none) "empty host has no SNI"
  check (tlsHostIsIpLiteral "10.0.0.255") "IPv4 literal"
  check (!tlsHostIsIpLiteral "256.1.1.1") "out-of-range octet is not an IP literal"
  check (!tlsHostIsIpLiteral "1.2.3") "three-octet name is not an IP literal"
  check (!tlsHostIsIpLiteral "cafe.example") "hex-ish DNS name is not an IPv6 literal"

-- ---------------------------------------------------------------------------
-- Schema binding and identifier quoting
-- ---------------------------------------------------------------------------

private def countOccurrences (hay needle : String) : Nat :=
  (hay.splitOn needle).length - 1

private def runSchemaSql : IO Unit := do
  check ((quoteIdentChecked "t" "app") == .ok "\"app\"") "plain identifier"
  check ((quoteIdentChecked "t" "we\"ird") == .ok "\"we\"\"ird\"") "embedded quote doubled"
  check ((quoteIdentChecked "t" "a\"; DROP SCHEMA public; --") ==
    .ok "\"a\"\"; DROP SCHEMA public; --\"") "injection stays inside one identifier"
  rejects (quoteIdentChecked "t" "") "empty identifier accepted"
  rejects (quoteIdentChecked "t" "a\x00b") "NUL identifier accepted"
  rejects (quoteIdentChecked "t" (String.ofList (List.replicate 64 'x'))) "64-byte identifier accepted"
  discard <| expect (quoteIdentChecked "t" (String.ofList (List.replicate 63 'x')))
  rejects (quoteIdentChecked "t" (String.ofList (List.replicate 32 'é'))) "64 UTF-8 bytes accepted"
  check ((qualifyChecked "benchmarks" "runs") == .ok "\"benchmarks\".\"runs\"") "qualified name"
  check ((({ schema := some "app" } : ConnConfig).schemaSearchPath?) == .ok (some "\"app\", public"))
    "default schema search_path"
  check ((({ schema := some "app", searchPath := some "ext" } : ConnConfig).schemaSearchPath?) ==
    .ok (some "\"app\", ext")) "schema + extra search_path"
  rejects ({ schema := some "" } : ConnConfig).validate "empty schema accepted"
  -- Startup options: one real -c switch per setting, hostile names stay escaped.
  let opts (cfg : ConnConfig) : String :=
    ((buildStartupParams cfg).find? (·.1 == "options")).map (·.2) |>.getD ""
  let ro := opts { schema := some "benchmarks", readOnly := true }
  check (ro == "-c default_transaction_read_only=on -c search_path=\"benchmarks\",\\ public")
    s!"read-only schema options: {ro}"
  let hostile := opts { schema := some "x -c role=admin" }
  check (countOccurrences ("" ++ " " ++ hostile) " -c " == 1)
    s!"schema name injected an extra startup switch: {hostile}"
  check (hostile == "-c search_path=\"x\\ -c\\ role=admin\",\\ public") s!"hostile options: {hostile}"
  check ((buildStartupParams {}).all (·.1 != "options")) "no options without schema/readOnly"
  -- URL surface.
  let cfg ← expect (ConnConfig.parseUrl "postgres://u@h/db?schema=app&read_only=true")
  check (cfg.schema == some "app" && cfg.readOnly) "schema/read_only URL params"
  rejects (ConnConfig.parseUrl "postgres://u@h/db?read_only=maybe") "bad read_only accepted"
  rejects (ConnConfig.parseUrl s!"postgres://u@h/db?schema={String.ofList (List.replicate 64 'a')}")
    "overlong schema in URL accepted"
  -- Channel scoping.
  let pc : PoolConfig := { conn := { schema := some "app" } }
  check (pc.scopedChannel "events" == "app.events") "scoped channel"
  check (pc.unscopedChannel? "app.events" == some "events") "unscoped channel"
  check (pc.unscopedChannel? "benchmarks.events" == none) "foreign schema channel must be dropped"
  check (({ conn := {} } : PoolConfig).scopedChannel "events" == "events") "unbound pool keeps channel"
  -- Backoff is exponential and capped.
  check ((List.range 12).map (reconnectBackoffMs 100 5000) ==
    [100, 200, 400, 800, 1600, 3200, 5000, 5000, 5000, 5000, 5000, 5000]) "reconnect backoff"
  check (reconnectBackoffMs 100 5000 1000000 == 5000) "huge attempt counts stay capped"

-- ---------------------------------------------------------------------------
-- Pool release/eviction with scripted transports
-- ---------------------------------------------------------------------------

private def scriptedPool (scripts : List (List (Option ByteArray))) (cfg : PoolConfig → PoolConfig := id) :
    IO (Pool × IO.Ref Nat × IO.Ref (Array (IO.Ref (Array ByteArray)))) := do
  let remaining ← IO.mkRef scripts
  let dialed ← IO.mkRef 0
  let writeLogs ← IO.mkRef #[]
  let mk : ConnConfig → IO (Except PgError Transport) := fun _ => do
    let script ← remaining.modifyGet fun
      | s :: rest => (s, rest)
      | [] => ([], [])
    dialed.modify (· + 1)
    let (t, writes, _) ← scriptedTransport script
    writeLogs.modify (·.push writes)
    return .ok t
  let pool ← expect (← Pool.new (cfg { conn := {}, makeTransport := some mk, maxConnections := 1 }))
  return (pool, dialed, writeLogs)

private def sentQueries (log : IO.Ref (Array ByteArray)) : IO (List String) := do
  let writes ← log.get
  return writes.toList.filterMap fun w =>
    if w.size > 5 && w.get! 0 == 'Q'.toNat.toUInt8 then
      String.fromUTF8? (w.extract 5 (w.size - 1))
    else none

private def runPool : IO Unit := do
  -- 1. Dirty release: BEGIN (extended protocol) without COMMIT is rolled back via a
  --    simple-query ROLLBACK and the connection is reused.
  let (pool, dialed, logs) ← scriptedPool [[some startupOk, some (commandDone "BEGIN" 'T'),
      some (commandDone "ROLLBACK" 'I'), some (commandDone "SELECT 1" 'I')]]
    (fun c => { c with idleProbeAfterMs := 1000000 })
  discard <| expect (← pool.withConn (fun c => ExceptT.mk (c.execUnit "BEGIN")))
  check ((← pool.stats) == (1, 0)) "rolled-back connection should return to the idle set"
  discard <| expect (← pool.withConn (execSimple "SELECT 1"))
  check ((← dialed.get) == 1) "clean connection should be reused after ROLLBACK"
  let some log := (← logs.get)[0]? | throw (IO.userError "no transport dialed")
  check ((← sentQueries log) == ["ROLLBACK", "SELECT 1"]) s!"unexpected query log {← sentQueries log}"
  pool.close
  -- 2. ROLLBACK fails (socket gone): the connection is discarded, never pooled.
  let (pool, _, _) ← scriptedPool [[some startupOk, some (commandDone "BEGIN" 'T')]]
  discard <| expect (← pool.withConn (fun c => ExceptT.mk (c.execUnit "BEGIN")))
  check ((← pool.stats) == (0, 0)) "connection with failed ROLLBACK must be evicted"
  pool.close
  -- 3. Failed transaction ('E') with rollback disabled is evicted.
  let (pool, _, _) ← scriptedPool [[some startupOk, some (commandDone "BEGIN" 'E')]]
    (fun c => { c with rollbackDirtyOnRelease := false })
  discard <| expect (← pool.withConn (fun c => ExceptT.mk (c.execUnit "BEGIN")))
  check ((← pool.stats) == (0, 0)) "in-error transaction must not be pooled"
  pool.close
  -- 4. Server terminated an idle connection: the probe evicts it and dials anew.
  let (pool, dialed, _) ← scriptedPool
    [[some startupOk, some (commandDone "SELECT 1" 'I'), some fatalTerminated],
     [some startupOk, some (commandDone "SELECT 2" 'I')]]
    (fun c => { c with idleProbeAfterMs := 0 })
  discard <| expect (← pool.withConn (execSimple "SELECT 1"))
  check ((← pool.stats) == (1, 0)) "healthy connection should be idle"
  let r ← expect (← pool.withConn (execSimple "SELECT 2"))
  check (r.commandTag == "SELECT 2") "fresh connection should serve the query"
  check ((← dialed.get) == 2) "terminated idle connection should have been replaced"
  pool.close
  -- 5. Bounded acquire: a nested acquire on a 1-slot pool times out, and the
  --    abandoned permit is recycled instead of leaking.
  let (pool, _, _) ← scriptedPool
    [[some startupOk, some (commandDone "SELECT 1" 'I'), some (commandDone "SELECT 3" 'I')]]
    (fun c => { c with acquireTimeoutMs := 150, idleProbeAfterMs := 1000000 })
  let started ← IO.monoMsNow
  let inner ← expect (← pool.withConn (do
    let nested ← (pool.withConn (execSimple "SELECT 2") : IO (Except PgError QueryResult))
    discard <| execSimple "SELECT 1"
    pure nested))
  let elapsed := (← IO.monoMsNow) - started
  match inner with
  | .error (.transport msg) => check (msg.startsWith "timed out") s!"unexpected timeout message {msg}"
  | _ => throw (IO.userError "nested acquire on a full pool should time out")
  check (elapsed ≥ 140) s!"acquire timed out too early ({elapsed} ms)"
  let third ← expect (← pool.withConn (execSimple "SELECT 3"))
  check (third.commandTag == "SELECT 3") "timed-out permit leaked; pool unusable"
  check ((← pool.stats) == (1, 0)) "pool accounting after timeout"
  pool.close
  -- 6. Closed pool refuses new work.
  check ((← pool.withConn (pure ())) matches .error (.closed _)) "closed pool accepted work"

def run : IO Unit := do
  runFraming
  runScram
  runTlsPolicy
  runSchemaSql
  runPool
  IO.println "LeanDb.Postgres hardening tests (framing, SCRAM, TLS policy, schema SQL, pool) PASS"

end Tests.PostgresHardening
