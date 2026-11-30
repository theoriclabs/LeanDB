import Std.Sync.Mutex
import LeanDbPgTls
import LeanDb.Postgres.Transport
import LeanDb.Postgres.Wire

namespace LeanDb.Postgres

/-- Host string handed to OpenSSL (IPv6 brackets removed). -/
def cleanTlsHost (host : String) : String :=
  if host.startsWith "[" && host.endsWith "]" then
    ((host.drop 1).dropEnd 1).toString
  else
    host

private def verifyModeOfSslMode : SslMode → Tls.VerifyMode
  | .verifyFull => .full
  | .verifyCa => .ca
  | .disable | .allow | .prefer | .require => .none

/-- Certificate policy for a config, matching libpq:
    * `verify-full` checks the chain and the host name / IP SAN;
    * `verify-ca` checks the chain only;
    * `require` with an explicit `sslrootcert` file behaves like `verify-ca`;
    * `sslrootcert=system` is only allowed with `verify-full` (libpq ≥ 16), since
      any public CA could otherwise vouch for an attacker's host. -/
def tlsVerifyModeFor (cfg : ConnConfig) : Except PgError Tls.VerifyMode := do
  if cfg.sslRootCert == some "system" && cfg.sslMode != .verifyFull && cfg.sslMode != .disable then
    throw (.config s!"weak sslmode \"{cfg.sslMode}\" may not be used with sslrootcert=system (use verify-full)")
  match cfg.sslMode, cfg.sslRootCert with
  | .require, some path => if path.isEmpty then return .none else return .ca
  | mode, _ => return verifyModeOfSslMode mode

/-- Whether an address literal (IPv4 or IPv6) — never sent as SNI and checked
    against IP SANs instead of DNS names. Mirrors the C `inet_pton` decision. -/
def tlsHostIsIpLiteral (host : String) : Bool :=
  let h := cleanTlsHost host
  let isV4 :=
    let parts := h.splitOn "."
    parts.length == 4 && parts.all fun p =>
      !p.isEmpty && p.length ≤ 3 && p.all Char.isDigit && p.toNat! ≤ 255
  let isV6 := h.contains ':' && h.all fun c => c.isDigit || c == ':' || c == '.' ||
    ('a' ≤ c.toLower && c.toLower ≤ 'f')
  isV4 || isV6

/-- SNI host name sent in ClientHello (`none` for IP literals and empty hosts). -/
def tlsSniHost? (host : String) : Option String :=
  let h := cleanTlsHost host
  if h.isEmpty || tlsHostIsIpLiteral h then none else some h

private def waitTransportWithDeadline (t : Transport) (deadline : Option Nat) :
    IO (Except PgError Bool) := do
  match deadline with
  | none => t.waitReadable
  | some endAt =>
      let now ← IO.monoMsNow
      if now ≥ endAt then return .ok false
      t.waitReadableTimeout (endAt - now)

private def flushWbio (mu : Std.Mutex Unit) (h : Tls.TlsHandle) (raw : Transport) :
    IO (Except PgError Unit) := do
  let out ← mu.atomically (liftM h.drain)
  if out.isEmpty then return .ok ()
  raw.send out

private def tlsIoError (e : IO.Error) : PgError :=
  .transport (toString e)

private def runTlsStep (mu : Std.Mutex Unit) (act : IO α) : IO (Except PgError α) := do
  try
    let v ← mu.atomically (liftM act)
    return .ok v
  catch e =>
    return .error (tlsIoError e)

/-- Wrap an existing byte-stream `Transport` in an OpenSSL/LibreSSL TLS session
    and drive the TLS handshake to completion. Respects `cfg.sslMode`,
    `cfg.sslRootCert`, `cfg.sslCert`, `cfg.sslKey`, and `cfg.sslPassword`. -/
def Transport.tls (raw : Transport) (cfg : ConnConfig) (deadline : Option Nat := none)
    (initialInput : ByteArray := ByteArray.empty) : IO (Except PgError Transport) := do
  if cfg.sslCert.isSome != cfg.sslKey.isSome then
    return .error (.config "sslcert and sslkey must both be specified together")
  let mode ← match tlsVerifyModeFor cfg with
    | .ok m => pure m
    | .error e => return .error e
  let handleRes : Except PgError Tls.TlsHandle ←
    try
      let h ← Tls.TlsHandle.new (cleanTlsHost cfg.host) mode
        cfg.sslRootCert cfg.sslCert cfg.sslKey cfg.sslPassword
      pure (.ok h)
    catch e =>
      pure (.error (tlsIoError e))
  let handle ← match handleRes with
    | .ok h => pure h
    | .error e => return .error e
  let mu ← Std.Mutex.new ()
  if !initialInput.isEmpty then
    if let .error e ← runTlsStep mu (handle.feed initialInput) then
      return .error e
  -- Drive TLS handshake
  let mut handshaking := true
  while handshaking do
    if let some endAt := deadline then
      if (← IO.monoMsNow) ≥ endAt then
        return .error (.transport "TLS handshake deadline expired")
    let step ← runTlsStep mu handle.handshake
    match ← flushWbio mu handle raw with
    | .error e => return .error e
    | .ok () => pure ()
    match step with
    | .error e => return .error e
    | .ok 0 => handshaking := false
    | .ok 1 => -- WANT_READ
        match ← waitTransportWithDeadline raw deadline with
        | .error e => return .error e
        | .ok false => return .error (.transport "TLS handshake deadline expired")
        | .ok true =>
            match ← raw.recv 65536 with
            | .error e => return .error e
            | .ok none => return .error (.transport "unexpected EOF during TLS handshake")
            | .ok (some chunk) =>
                if chunk.isEmpty then
                  return .error (.transport "unexpected EOF during TLS handshake")
                if let .error e ← runTlsStep mu (handle.feed chunk) then
                  return .error e
    | .ok _ => pure () -- WANT_WRITE already flushed above

  let closedRef ← IO.mkRef false
  let waitReadableLoop (deadline? : Option Nat) : IO (Except PgError Bool) := do
    if ← closedRef.get then return .ok false
    let mut result : Option (Except PgError Bool) := none
    while result.isNone do
      if ← closedRef.get then
        result := some (.ok false)
        break
      let pending ← runTlsStep mu handle.hasPending
      match ← flushWbio mu handle raw with
      | .error e =>
          result := some (.error e)
          break
      | .ok () => pure ()
      match pending with
      | .error e =>
          result := some (.error e)
      | .ok 1 =>
          result := some (.ok true)
      | .ok 2 =>
          result := some (.error (.transport "unexpected EOF from PostgreSQL server"))
      | .ok 3 =>
          pure () -- WANT_WRITE flushed above, re-check
      | .ok _ =>
          let ready ← match deadline? with
            | none => raw.waitReadable
            | some endAt =>
                let now ← IO.monoMsNow
                if now ≥ endAt then pure (.ok false)
                else raw.waitReadableTimeout (endAt - now)
          match ready with
          | .error e => result := some (.error e)
          | .ok false => result := some (.ok false)
          | .ok true =>
              match ← raw.recv 65536 with
              | .error e => result := some (.error e)
              | .ok none => result := some (.error (.transport "unexpected EOF from PostgreSQL server"))
              | .ok (some chunk) =>
                  if chunk.isEmpty then
                    result := some (.error (.transport "unexpected EOF from PostgreSQL server"))
                  else if let .error e ← runTlsStep mu (handle.feed chunk) then
                    result := some (.error e)
    return result.getD (.ok false)

  return .ok {
    send := fun bytes => do
      if ← closedRef.get then return .error (.closed "transport is closed")
      if bytes.isEmpty then return .ok ()
      let mut offset : Nat := 0
      while offset < bytes.size do
        if ← closedRef.get then return .error (.closed "transport is closed")
        let res ← runTlsStep mu (handle.write bytes offset.toUSize)
        match ← flushWbio mu handle raw with
        | .error e => return .error e
        | .ok () => pure ()
        match res with
        | .error e => return .error e
        | .ok (0, written) =>
            if written.toNat == 0 then
              return .error (.transport "TLS write made no progress")
            offset := offset + written.toNat
        | .ok (1, _) => -- WANT_READ
            match ← raw.recv 65536 with
            | .error e => return .error e
            | .ok none => return .error (.transport "unexpected EOF during TLS write")
            | .ok (some chunk) =>
                if chunk.isEmpty then return .error (.transport "unexpected EOF during TLS write")
                if let .error e ← runTlsStep mu (handle.feed chunk) then
                  return .error e
        | .ok (2, _) => pure () -- WANT_WRITE flushed above
        | .ok (_, _) => return .error (.transport "TLS connection closed during write")
      return .ok ()

    recv := fun maxBytes => do
      if ← closedRef.get then return .ok none
      if maxBytes == 0 then return .ok (some ByteArray.empty)
      let mut out : Option (Except PgError (Option ByteArray)) := none
      while out.isNone do
        if ← closedRef.get then
          out := some (.ok none)
          break
        let res ← runTlsStep mu (handle.read maxBytes.toUSize)
        match ← flushWbio mu handle raw with
        | .error e =>
            out := some (.error e)
            break
        | .ok () => pure ()
        match res with
        | .error e => out := some (.error e)
        | .ok (0, chunk) =>
            if !chunk.isEmpty then
              out := some (.ok (some chunk))
        | .ok (3, _) =>
            out := some (.ok none)
        | .ok (2, _) =>
            pure () -- WANT_WRITE flushed above
        | .ok (_, _) => -- WANT_READ
            match ← raw.recv 65536 with
            | .error e => out := some (.error e)
            | .ok none => out := some (.ok none)
            | .ok (some chunk) =>
                if chunk.isEmpty then
                  out := some (.ok none)
                else if let .error e ← runTlsStep mu (handle.feed chunk) then
                  out := some (.error e)
      return out.getD (.ok none)

    waitReadable := waitReadableLoop none

    waitReadableTimeout := fun timeoutMs => do
      let deadline := (← IO.monoMsNow) + timeoutMs
      waitReadableLoop (some deadline)

    cancelRecv := raw.cancelRecv

    close := do
      let already ← closedRef.modifyGet fun c => (c, true)
      if !already then
        try raw.cancelRecv catch _ => pure ()
        try
          let out ← mu.atomically do
            liftM handle.shutdown
            let out ← liftM handle.drain
            liftM handle.close
            return out
          if !out.isEmpty then
            let _ ← raw.send out
            pure ()
        catch _ => pure ()
        try raw.close catch _ => pure ()
  }

/-- Perform the PostgreSQL `SSLRequest` (`80877103`) pre-startup negotiation over an
    already-open raw `Transport` and upgrade to TLS when the server replies `'S'`.
    Returns `(isTls, transport)`. Fails closed when `cfg.sslMode.requiresTls` is
    true and the server replies `'N'` or fails TLS negotiation. -/
def Transport.negotiatePgSsl (raw : Transport) (cfg : ConnConfig)
    (deadline : Option Nat := none) : IO (Except PgError (Bool × Transport)) := do
  match ← raw.send encodeSslRequest with
  | .error e => return .error e
  | .ok () => pure ()
  match ← waitTransportWithDeadline raw deadline with
  | .error e => return .error e
  | .ok false => return .error (.transport "PostgreSQL SSLRequest deadline expired")
  | .ok true => pure ()
  match ← raw.recv 65536 with
  | .error e => return .error e
  | .ok none => return .error (.transport "unexpected EOF awaiting PostgreSQL SSLRequest response")
  | .ok (some chunk) =>
      if chunk.isEmpty then
        return .error (.transport "unexpected empty response to PostgreSQL SSLRequest")
      let resp := decodeSslResponse (chunk.get! 0)
      let trailing := if chunk.size > 1 then chunk.extract 1 chunk.size else ByteArray.empty
      match resp with
      | .accepted =>
          match ← Transport.tls raw cfg deadline trailing with
          | .ok tlsTransport => return .ok (true, tlsTransport)
          | .error e => return .error e
      | .rejected =>
          if cfg.sslMode.requiresTls then
            return .error (.transport s!"PostgreSQL server refused SSL/TLS (sslmode={cfg.sslMode})")
          if !trailing.isEmpty then
            return .error (.protocol "unexpected trailing bytes after PostgreSQL SSL rejection ('N')")
          return .ok (false, raw)
      | .unexpected b =>
          return .error (.protocol s!"unexpected byte {b} in response to PostgreSQL SSLRequest")

/-- Open a PostgreSQL `Transport` honoring `cfg.sslMode` (`disable`, `allow`,
    `prefer`, `require`, `verify-ca`, `verify-full`). Never downgrades `require`,
    `verify-ca`, or `verify-full` to plaintext. -/
def Transport.connect (cfg : ConnConfig) (deadline? : Option Nat := none) :
    IO (Except PgError Transport) := do
  if cfg.sslCert.isSome != cfg.sslKey.isSome then
    return .error (.config "sslcert and sslkey must both be specified together")
  let deadline ← match deadline? with
    | some d => pure (some d)
    | none =>
        if cfg.connectTimeoutMs == 0 then pure none
        else pure (some ((← IO.monoMsNow) + cfg.connectTimeoutMs))
  match cfg.sslMode with
  | .disable | .allow =>
      Transport.openRawTcp cfg deadline
  | .prefer =>
      let raw ← match ← Transport.openRawTcp cfg deadline with
        | .ok t => pure t
        | .error e => return .error e
      match ← Transport.negotiatePgSsl raw cfg deadline with
      | .ok (_, transport) => return .ok transport
      | .error e =>
          try raw.close catch _ => pure ()
          if let some endAt := deadline then
            if (← IO.monoMsNow) ≥ endAt then
              return .error e
          Transport.openRawTcp cfg deadline
  | .require | .verifyCa | .verifyFull =>
      let raw ← match ← Transport.openRawTcp cfg deadline with
        | .ok t => pure t
        | .error e => return .error e
      match ← Transport.negotiatePgSsl raw cfg deadline with
      | .ok (true, transport) => return .ok transport
      | .ok (false, _) =>
          try raw.close catch _ => pure ()
          return .error (.transport s!"PostgreSQL server refused SSL/TLS (sslmode={cfg.sslMode})")
      | .error e =>
          try raw.close catch _ => pure ()
          return .error e

end LeanDb.Postgres
