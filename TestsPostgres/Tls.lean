import LeanDb.Postgres.Pool

namespace TestsPostgres.Tls

open LeanDb.Postgres

private def check (pass : Bool) (message : String) : IO Unit :=
  unless pass do throw (IO.userError message)

private def expect [ToString ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error err => throw (IO.userError (toString err))

private def scriptedTransport (chunks : List (Option ByteArray)) :
    IO (Transport × IO.Ref (Array ByteArray)) := do
  let pending ← IO.mkRef chunks
  let writes ← IO.mkRef #[]
  let ready : IO (Except PgError Bool) := do
    pending.modifyGet fun
      | none :: tail => (.ok false, tail)
      | [] => (.ok false, [])
      | chunks => (.ok true, chunks)
  let transport : Transport := {
    send := fun data => do
      writes.modify (·.push data)
      return .ok ()
    recv := fun _ =>
      pending.modifyGet fun
        | head :: tail => (.ok head, tail)
        | [] => (.ok none, [])
    waitReadable := ready
    waitReadableTimeout := fun _ => ready
    cancelRecv := pure ()
    close := pure ()
  }
  return (transport, writes)

private def findOpenssl : IO String := do
  let preferred := "/opt/homebrew/opt/openssl@3/bin/openssl"
  if ← System.FilePath.pathExists preferred then
    return preferred
  return "openssl"

private def runCmd (cmd : String) (args : Array String) : IO Unit := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then
    throw (IO.userError s!"{cmd} {args.toList} failed ({out.exitCode}): {out.stderr}")

private def generateCerts (dir : System.FilePath) : IO Unit := do
  let openssl ← findOpenssl
  -- CA key & cert
  runCmd openssl #["genrsa", "-out", (dir / "ca.key").toString, "2048"]
  runCmd openssl #[
    "req", "-x509", "-new", "-nodes",
    "-key", (dir / "ca.key").toString,
    "-sha256", "-days", "2",
    "-subj", "/CN=LeanDB Test CA",
    "-out", (dir / "ca.crt").toString
  ]
  -- Wrong CA cert (untrusted)
  runCmd openssl #["genrsa", "-out", (dir / "wrong_ca.key").toString, "2048"]
  runCmd openssl #[
    "req", "-x509", "-new", "-nodes",
    "-key", (dir / "wrong_ca.key").toString,
    "-sha256", "-days", "2",
    "-subj", "/CN=Wrong Test CA",
    "-out", (dir / "wrong_ca.crt").toString
  ]
  -- Server cert matching localhost and 127.0.0.1
  IO.FS.writeFile (dir / "server.ext")
    "subjectAltName=DNS:localhost,IP:127.0.0.1\nextendedKeyUsage=serverAuth\n"
  runCmd openssl #["genrsa", "-out", (dir / "server.key").toString, "2048"]
  runCmd openssl #[
    "req", "-new", "-key", (dir / "server.key").toString,
    "-subj", "/CN=localhost",
    "-out", (dir / "server.csr").toString
  ]
  runCmd openssl #[
    "x509", "-req",
    "-in", (dir / "server.csr").toString,
    "-CA", (dir / "ca.crt").toString,
    "-CAkey", (dir / "ca.key").toString,
    "-CAcreateserial",
    "-out", (dir / "server.crt").toString,
    "-days", "2", "-sha256",
    "-extfile", (dir / "server.ext").toString
  ]
  -- Wrong-host server cert signed by the valid CA (tests verify-ca vs verify-full)
  IO.FS.writeFile (dir / "wrong_host.ext")
    "subjectAltName=DNS:wrong.example.com\nextendedKeyUsage=serverAuth\n"
  runCmd openssl #["genrsa", "-out", (dir / "wrong_host.key").toString, "2048"]
  runCmd openssl #[
    "req", "-new", "-key", (dir / "wrong_host.key").toString,
    "-subj", "/CN=wrong.example.com",
    "-out", (dir / "wrong_host.csr").toString
  ]
  runCmd openssl #[
    "x509", "-req",
    "-in", (dir / "wrong_host.csr").toString,
    "-CA", (dir / "ca.crt").toString,
    "-CAkey", (dir / "ca.key").toString,
    "-CAcreateserial",
    "-out", (dir / "wrong_host.crt").toString,
    "-days", "2", "-sha256",
    "-extfile", (dir / "wrong_host.ext").toString
  ]
  -- Client cert + encrypted key (passphrase = "client-pass-secret")
  IO.FS.writeFile (dir / "client.ext") "extendedKeyUsage=clientAuth\n"
  runCmd openssl #[
    "genrsa", "-aes256", "-passout", "pass:client-pass-secret",
    "-out", (dir / "client.key").toString, "2048"
  ]
  runCmd openssl #[
    "req", "-new", "-key", (dir / "client.key").toString,
    "-passin", "pass:client-pass-secret",
    "-subj", "/CN=leandb_client",
    "-out", (dir / "client.csr").toString
  ]
  runCmd openssl #[
    "x509", "-req",
    "-in", (dir / "client.csr").toString,
    "-CA", (dir / "ca.crt").toString,
    "-CAkey", (dir / "ca.key").toString,
    "-CAcreateserial",
    "-out", (dir / "client.crt").toString,
    "-days", "2", "-sha256",
    "-extfile", (dir / "client.ext").toString
  ]

private def mockPgTlsServerScript : String := r#"
import socket, ssl, struct, sys, threading

mode = sys.argv[1] # "ssl" | "reject_ssl" | "allow_upgrade" | "client_cert"
certfile = sys.argv[2]
keyfile = sys.argv[3]
cafile = sys.argv[4]

srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
srv.bind(("127.0.0.1", 0))
srv.listen(16)
port = srv.getsockname()[1]
print(port, flush=True)

def read_exact(sock, n):
    buf = bytearray()
    while len(buf) < n:
        chunk = sock.recv(n - len(buf))
        if not chunk:
            return None
        buf.extend(chunk)
    return bytes(buf)

def frame(tag, body):
    return tag + struct.pack(">I", len(body) + 4) + body

def error_msg(code, msg):
    body = b"S" + b"ERROR\x00" + b"V" + b"ERROR\x00" + b"C" + code.encode() + b"\x00" + b"M" + msg.encode() + b"\x00\x00"
    return frame(b"E", body)

def send_ready(sock):
    auth_ok = frame(b"R", struct.pack(">I", 0))
    pstatus = frame(b"S", b"server_version\x0016.0\x00")
    bkd = frame(b"K", struct.pack(">ii", 1234, 5678))
    rfq = frame(b"Z", b"I")
    sock.sendall(auth_ok + pstatus + bkd + rfq)

def handle_queries(sock):
    while True:
        hdr = read_exact(sock, 5)
        if hdr is None:
            return
        tag = hdr[0:1]
        length = struct.unpack(">I", hdr[1:5])[0]
        payload = read_exact(sock, length - 4) if length > 4 else b""
        if tag == b"X":
            return
        elif tag == b"Q":
            sql = payload.rstrip(b"\x00").decode("utf-8", errors="replace")
            if "NOTIFY_ME" in sql:
                # Coalesce two notifications in a single TLS record
                n1 = frame(b"A", struct.pack(">i", 1234) + b"tls_chan\x00one\x00")
                n2 = frame(b"A", struct.pack(">i", 1234) + b"tls_chan\x00two\x00")
                cc = frame(b"C", b"NOTIFY\x00")
                rfq = frame(b"Z", b"I")
                sock.sendall(n1 + n2 + cc + rfq)
            else:
                # Return single int8 column 'val' = 42
                col = b"val\x00" + struct.pack(">Ihihih", 0, 0, 20, 8, -1, 0)
                rd = frame(b"T", struct.pack(">H", 1) + col)
                val = b"42"
                dr = frame(b"D", struct.pack(">HI", 1, len(val)) + val)
                cc = frame(b"C", b"SELECT 1\x00")
                rfq = frame(b"Z", b"I")
                sock.sendall(rd + dr + cc + rfq)
        elif tag == b"P":
            # Extended query pipeline: expect Parse, Bind, Describe, Execute, Sync
            # Drain up to Sync ('S')
            while tag != b"S":
                hdr = read_exact(sock, 5)
                if hdr is None:
                    return
                tag = hdr[0:1]
                length = struct.unpack(">I", hdr[1:5])[0]
                if length > 4:
                    _ = read_exact(sock, length - 4)
            col = b"val\x00" + struct.pack(">Ihihih", 0, 0, 20, 8, -1, 0)
            resp = (
                frame(b"1", b"")
                + frame(b"2", b"")
                + frame(b"T", struct.pack(">H", 1) + col)
                + frame(b"D", struct.pack(">HI", 1, 2) + b"42")
                + frame(b"C", b"SELECT 1\x00")
                + frame(b"Z", b"I")
            )
            sock.sendall(resp)

def handle_client(conn):
    try:
        len_bytes = read_exact(conn, 4)
        if len_bytes is None:
            return
        msg_len = struct.unpack(">I", len_bytes)[0]
        body = read_exact(conn, msg_len - 4)
        if body is None:
            return
        code = struct.unpack(">I", body[:4])[0]
        if code == 80877103:
            if mode == "reject_ssl":
                conn.sendall(b"N")
                # Wait for plaintext StartupMessage (if prefer)
                s_len = read_exact(conn, 4)
                if s_len is None:
                    return
                sm_len = struct.unpack(">I", s_len)[0]
                _ = read_exact(conn, sm_len - 4)
                send_ready(conn)
                handle_queries(conn)
                return
            conn.sendall(b"S")
            ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
            ctx.minimum_version = ssl.TLSVersion.TLSv1_2
            ctx.load_cert_chain(certfile=certfile, keyfile=keyfile)
            if mode == "client_cert":
                ctx.load_verify_locations(cafile=cafile)
                ctx.verify_mode = ssl.CERT_REQUIRED
            tls_sock = ctx.wrap_socket(conn, server_side=True)
            try:
                s_len = read_exact(tls_sock, 4)
                if s_len is None:
                    return
                sm_len = struct.unpack(">I", s_len)[0]
                _ = read_exact(tls_sock, sm_len - 4)
                send_ready(tls_sock)
                handle_queries(tls_sock)
            finally:
                try:
                    tls_sock.close()
                except Exception:
                    pass
        elif code == 196608:
            if mode == "allow_upgrade":
                conn.sendall(error_msg("28000", "no pg_hba.conf entry for non-SSL"))
                return
            send_ready(conn)
            handle_queries(conn)
    except Exception:
        pass
    finally:
        try:
            conn.close()
        except Exception:
            pass

while True:
    try:
        c, _ = srv.accept()
        t = threading.Thread(target=handle_client, args=(c,), daemon=True)
        t.start()
    except Exception:
        break
"#

private def withMockTlsServer (mode : String) (cert key ca : System.FilePath)
    (act : UInt16 → IO α) : IO α := do
  let dir := cert.parent.getD (System.FilePath.mk "/tmp")
  let scriptPath := dir / s!"mock_pg_{mode}.py"
  IO.FS.writeFile scriptPath mockPgTlsServerScript
  let child ← IO.Process.spawn {
    cmd := "python3"
    args := #[scriptPath.toString, mode, cert.toString, key.toString, ca.toString]
    stdout := .piped
    stderr := .inherit
  }
  try
    let portLine ← child.stdout.getLine
    let some port := portLine.trimAscii.toString.toNat?
      | throw (IO.userError s!"mock TLS server did not report a port (got {repr portLine})")
    act port.toUInt16
  finally
    try child.kill catch _ => pure ()
    try discard child.wait catch _ => pure ()

private def query42 (url : String) : IO Int64 := do
  let conn ← expect (← Conn.connectUrl url)
  try
    let some row ← expect (← conn.queryOne? "SELECT 42")
      | throw (IO.userError "missing SELECT 42 row")
    expect (row.getAs (α := Int64) 0)
  finally
    conn.close

private def runOfflineFramingAndConfig : IO Unit := do
  -- 1. SSLRequest framing
  check (encodeSslRequest == ⟨#[0, 0, 0, 8, 0x04, 0xD2, 0x16, 0x2F]⟩)
    "SSLRequest framing did not match 8-byte PostgreSQL protocol header (80877103)"
  check (decodeSslResponse 0x53 == .accepted) "decodeSslResponse 'S'"
  check (decodeSslResponse 0x4E == .rejected) "decodeSslResponse 'N'"
  check (decodeSslResponse 0x45 == .unexpected 0x45) "decodeSslResponse 'E'"

  -- 2. URL parsing & secret redaction
  let cfg ← expect (ConnConfig.parseUrl
    "postgresql://alice:top_secret_pw@db.internal:5432/prod?sslmode=verify-full&sslrootcert=/ca.pem&sslcert=/c.pem&sslkey=/k.pem&sslpassword=key_secret_pw")
  check (cfg.sslMode == .verifyFull && cfg.sslRootCert == some "/ca.pem" &&
    cfg.sslCert == some "/c.pem" && cfg.sslKey == some "/k.pem" &&
    cfg.sslPassword == some "key_secret_pw") "TLS URL params were not parsed"
  let rendered := reprStr cfg
  check ((rendered.splitOn "top_secret_pw").length == 1) "Repr exposed password"
  check ((rendered.splitOn "key_secret_pw").length == 1) "Repr exposed sslpassword"
  check ((rendered.splitOn "/k.pem").length == 1) "Repr exposed sslkey path"

  for mode in ["disable", "allow", "prefer", "require", "verify-ca", "verify-full"] do
    let parsed ← expect (ConnConfig.parseUrl s!"postgresql://127.0.0.1/db?sslmode={mode}")
    check (parsed.sslMode.toString == mode) s!"sslmode round-trip failed for {mode}"

  match ConnConfig.parseUrl "postgresql://127.0.0.1/db?sslmode=bogus" with
  | .error (.config _) => pure ()
  | _ => throw (IO.userError "unknown sslmode was accepted")

  match ConnConfig.parseUrl "postgresql://127.0.0.1/db?sslcert=/c.pem" with
  | .error (.config _) => pure ()
  | _ => throw (IO.userError "sslcert without sslkey was accepted")

  match ConnConfig.parseUrl "postgresql://127.0.0.1/db?sslpassword=secret_val%ZZ" with
  | .error (.config msg) =>
      check ((msg.splitOn "secret_val").length == 1) "parseUrl error leaked sslpassword"
  | _ => throw (IO.userError "malformed sslpassword escape was accepted")

  -- 3. Transport.tcp fail-closed behavior
  for mode in [SslMode.require, SslMode.verifyCa, SslMode.verifyFull] do
    match ← Transport.tcp { host := "127.0.0.1", sslMode := mode } with
    | .error (.transport _) => pure ()
    | _ => throw (IO.userError s!"Transport.tcp did not fail closed on sslmode={mode}")
  match ← Transport.tcp { host := "db.example.com", sslMode := .prefer } with
  | .error (.transport _) => pure ()
  | _ => throw (IO.userError "Transport.tcp allowed remote plaintext without sslmode=disable")

  -- 4. SSLRequest 'N' fail-closed for require/verify-ca/verify-full vs prefer fallback
  for mode in [SslMode.require, SslMode.verifyCa, SslMode.verifyFull] do
    let (raw, writes) ← scriptedTransport [some ⟨#[0x4E]⟩]
    match ← Transport.negotiatePgSsl raw { host := "127.0.0.1", sslMode := mode } with
    | .error (.transport _) =>
        let ws ← writes.get
        check (ws == #[encodeSslRequest])
          s!"sslmode={mode} sent unexpected bytes after SSLRequest rejection"
    | _ => throw (IO.userError s!"sslmode={mode} did not fail closed on 'N'")

  let (rawPrefer, writesPrefer) ← scriptedTransport [some ⟨#[0x4E]⟩]
  match ← Transport.negotiatePgSsl rawPrefer { host := "127.0.0.1", sslMode := .prefer } with
  | .ok (false, _) =>
      check ((← writesPrefer.get) == #[encodeSslRequest]) "prefer did not send SSLRequest"
  | _ => throw (IO.userError "sslmode=prefer did not downgrade cleanly on 'N'")

  -- 5. SSLRequest 'S' followed by immediate EOF must fail closed
  let (rawEof, _) ← scriptedTransport [some ⟨#[0x53]⟩, none]
  match ← Transport.negotiatePgSsl rawEof { host := "127.0.0.1", sslMode := .require } with
  | .error (.transport _) => pure ()
  | _ => throw (IO.userError "SSLRequest 'S' + EOF did not fail closed")

private def runLiveMockTls : IO Unit := do
  let dir := System.FilePath.mk s!"/tmp/leandb_tls_test_{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  try
    generateCerts dir
    let ca := dir / "ca.crt"
    let wrongCa := dir / "wrong_ca.crt"
    let srvCert := dir / "server.crt"
    let srvKey := dir / "server.key"
    let wrongCert := dir / "wrong_host.crt"
    let wrongKey := dir / "wrong_host.key"
    let cliCert := dir / "client.crt"
    let cliKey := dir / "client.key"

    -- A. Valid cert for localhost / 127.0.0.1
    withMockTlsServer "ssl" srvCert srvKey ca fun port => do
      -- require (encrypts without CA verification)
      check ((← query42 s!"postgresql://u@127.0.0.1:{port}/db?sslmode=require") == 42)
        "sslmode=require failed against TLS server"
      -- verify-ca with valid CA
      check ((← query42 s!"postgresql://u@127.0.0.1:{port}/db?sslmode=verify-ca&sslrootcert={ca}") == 42)
        "sslmode=verify-ca failed against valid CA"
      -- verify-full with IP 127.0.0.1
      check ((← query42 s!"postgresql://u@127.0.0.1:{port}/db?sslmode=verify-full&sslrootcert={ca}") == 42)
        "sslmode=verify-full failed against IP SAN 127.0.0.1"
      -- verify-full with DNS localhost
      check ((← query42 s!"postgresql://u@localhost:{port}/db?sslmode=verify-full&sslrootcert={ca}") == 42)
        "sslmode=verify-full failed against DNS SAN localhost"
      -- verify-ca & verify-full fail closed against untrusted CA
      for mode in ["verify-ca", "verify-full"] do
        match ← Conn.connectUrl s!"postgresql://u@127.0.0.1:{port}/db?sslmode={mode}&sslrootcert={wrongCa}" with
        | .error (.transport _) => pure ()
        | .ok c => c.close; throw (IO.userError s!"sslmode={mode} accepted untrusted CA")
        | .error e => throw (IO.userError s!"unexpected error for untrusted CA ({mode}): {e}")
      -- Async notification wait + coalesced multi-message TLS record + cancelWait
      let conn ← expect (← Conn.connectUrl s!"postgresql://u@127.0.0.1:{port}/db?sslmode=verify-full&sslrootcert={ca}")
      try
        let _ ← expect (← conn.execSimple "NOTIFY_ME")
        let n1 ← expect (← conn.waitNotificationTimeout 1000)
        let n2 ← expect (← conn.waitNotificationTimeout 1000)
        check (n1.map (·.payload) == some "one" && n2.map (·.payload) == some "two")
          "coalesced TLS notifications were not both delivered"
        let tNone ← expect (← conn.waitNotificationTimeout 40)
        check tNone.isNone "unexpected TLS notification after queue drained"
      finally
        conn.close

    -- B. Wrong-host cert signed by valid CA: verify-ca succeeds, verify-full fails closed
    withMockTlsServer "ssl" wrongCert wrongKey ca fun port => do
      check ((← query42 s!"postgresql://u@127.0.0.1:{port}/db?sslmode=verify-ca&sslrootcert={ca}") == 42)
        "sslmode=verify-ca rejected valid CA when hostname differed"
      match ← Conn.connectUrl s!"postgresql://u@127.0.0.1:{port}/db?sslmode=verify-full&sslrootcert={ca}" with
      | .error (.transport _) => pure ()
      | .ok c => c.close; throw (IO.userError "sslmode=verify-full accepted mismatched hostname")
      | .error e => throw (IO.userError s!"unexpected error for hostname mismatch: {e}")

    -- C. Mutual TLS (client cert + encrypted client key with sslpassword)
    withMockTlsServer "client_cert" srvCert srvKey ca fun port => do
      check ((← query42 s!"postgresql://u@localhost:{port}/db?sslmode=verify-full&sslrootcert={ca}&sslcert={cliCert}&sslkey={cliKey}&sslpassword=client-pass-secret") == 42)
        "mutual TLS with encrypted client key failed"
      match ← Conn.connectUrl s!"postgresql://u@localhost:{port}/db?sslmode=verify-full&sslrootcert={ca}" with
      | .error (.transport _) => pure ()
      | .ok c => c.close; throw (IO.userError "mutual TLS server allowed connection without client cert")
      | .error _ => pure ()

    -- D. Server rejects SSLRequest with 'N': prefer falls back, require/verify-* fail closed
    withMockTlsServer "reject_ssl" srvCert srvKey ca fun port => do
      check ((← query42 s!"postgresql://u@127.0.0.1:{port}/db?sslmode=prefer") == 42)
        "sslmode=prefer did not fall back on 'N'"
      for mode in ["require", "verify-ca", "verify-full"] do
        match ← Conn.connectUrl s!"postgresql://u@127.0.0.1:{port}/db?sslmode={mode}&sslrootcert={ca}" with
        | .error (.transport _) => pure ()
        | .ok c => c.close; throw (IO.userError s!"sslmode={mode} downgraded after 'N'")
        | .error e => throw (IO.userError s!"unexpected error on 'N' for {mode}: {e}")

    -- E. sslmode=allow upgrades to TLS when plaintext StartupMessage returns 28000
    withMockTlsServer "allow_upgrade" srvCert srvKey ca fun port => do
      check ((← query42 s!"postgresql://u@127.0.0.1:{port}/db?sslmode=allow") == 42)
        "sslmode=allow did not upgrade to TLS after 28000 rejection"
  finally
    try IO.FS.removeDirAll dir catch _ => pure ()

def run : IO Unit := do
  runOfflineFramingAndConfig
  runLiveMockTls
  IO.println "LeanDb.Postgres TLS tests (SSLRequest, verify-full/ca/require/prefer/allow, mTLS) PASS"

end TestsPostgres.Tls
