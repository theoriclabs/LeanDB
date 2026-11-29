namespace LeanDb.Postgres.Tls

private opaque TlsHandlePointed : NonemptyType

/-- Opaque OpenSSL/LibreSSL session handle backed by memory BIOs. -/
def TlsHandle : Type := TlsHandlePointed.type

instance : Nonempty TlsHandle := TlsHandlePointed.property

/-- Certificate verification policy passed to the C FFI (`0` = encrypt only,
    `1` = verify CA chain, `2` = verify CA chain + hostname/IP). -/
inductive VerifyMode where
  | none
  | ca
  | full
  deriving Repr, BEq, DecidableEq, Inhabited

def VerifyMode.toUInt8 : VerifyMode → UInt8
  | .none => 0
  | .ca => 1
  | .full => 2

@[extern "leandb_pg_tls_new"]
opaque TlsHandle.newRaw
    (host : @& String)
    (verifyMode : UInt8)
    (rootCert : @& Option String)
    (clientCert : @& Option String)
    (clientKey : @& Option String)
    (keyPassword : @& Option String) : IO TlsHandle

def TlsHandle.new
    (host : String)
    (verifyMode : VerifyMode)
    (rootCert clientCert clientKey keyPassword : Option String := none) : IO TlsHandle :=
  TlsHandle.newRaw host verifyMode.toUInt8 rootCert clientCert clientKey keyPassword

@[extern "leandb_pg_tls_feed"]
opaque TlsHandle.feed (h : @& TlsHandle) (data : @& ByteArray) : IO Unit

@[extern "leandb_pg_tls_drain"]
opaque TlsHandle.drain (h : @& TlsHandle) : IO ByteArray

/-- Step the TLS handshake. Returns `0` = complete, `1` = wantRead, `2` = wantWrite. -/
@[extern "leandb_pg_tls_handshake"]
opaque TlsHandle.handshake (h : @& TlsHandle) : IO UInt8

/-- Write from `data[offset:]`. Returns `(status, bytesWritten)` where `status` is
    `0` = ok, `1` = wantRead, `2` = wantWrite, `3` = eof. -/
@[extern "leandb_pg_tls_write"]
opaque TlsHandle.write (h : @& TlsHandle) (data : @& ByteArray) (offset : USize) : IO (UInt8 × USize)

/-- Read up to `maxBytes` plaintext bytes. Returns `(status, bytes)` where `status` is
    `0` = ok, `1` = wantRead, `2` = wantWrite, `3` = eof. -/
@[extern "leandb_pg_tls_read"]
opaque TlsHandle.read (h : @& TlsHandle) (maxBytes : USize) : IO (UInt8 × ByteArray)

/-- Check if decrypted or complete TLS record data is immediately readable without network I/O.
    Returns `0` = need more bytes, `1` = readable, `2` = clean EOF, `3` = wantWrite. -/
@[extern "leandb_pg_tls_has_pending"]
opaque TlsHandle.hasPending (h : @& TlsHandle) : IO UInt8

@[extern "leandb_pg_tls_shutdown"]
opaque TlsHandle.shutdown (h : @& TlsHandle) : IO Unit

@[extern "leandb_pg_tls_close"]
opaque TlsHandle.close (h : @& TlsHandle) : IO Unit

end LeanDb.Postgres.Tls
