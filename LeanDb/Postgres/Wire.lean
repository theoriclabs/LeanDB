import LeanDb.Postgres.Error
import LeanDb.Postgres.Transport

namespace LeanDb.Postgres

/-! # PostgreSQL v3.0 wire protocol codec & buffered stream reader

Pure message encoders (`StartupMessage`, `PasswordMessage`, `SASLInitialResponse`,
`SASLResponse`, `Query`, `Parse`, `Bind`, `Describe`, `Execute`, `Close`,
`Sync`, `Flush`, `Terminate`), pure backend message decoder (`BackendMsg`),
and buffered stream reader (`WireConn`).
-/

/-- Backend transaction indicator from `ReadyForQuery ('Z')`. -/
inductive TxStatus where
  | idle     -- 'I'
  | inTx     -- 'T'
  | failedTx -- 'E'
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Column descriptor from `RowDescription ('T')`. -/
structure FieldDesc where
  name : String
  tableOid : UInt32
  columnAttr : Int16
  typeOid : UInt32
  typeSize : Int16
  typeModifier : Int32
  formatCode : UInt16
  deriving Repr, BEq, Inhabited

/-- Asynchronous `LISTEN`/`NOTIFY` payload from `NotificationResponse ('A')`. -/
structure PgNotification where
  backendPid : Int32
  channel : String
  payload : String
  deriving Repr, BEq, Inhabited

/-- Authentication challenge from `Authentication ('R')`. -/
inductive AuthRequest where
  | ok
  | cleartext
  | md5 (salt : ByteArray)
  | sasl (mechanisms : Array String)
  | saslContinue (data : ByteArray)
  | saslFinal (data : ByteArray)
  | unsupported (code : UInt32)
  deriving BEq

instance : Repr AuthRequest where
  reprPrec
    | .ok, _ => "AuthRequest.ok"
    | .cleartext, _ => "AuthRequest.cleartext"
    | .md5 salt, _ => f!"AuthRequest.md5 <{salt.size} bytes>"
    | .sasl mechs, _ => f!"AuthRequest.sasl {repr mechs}"
    | .saslContinue data, _ => f!"AuthRequest.saslContinue <{data.size} bytes>"
    | .saslFinal data, _ => f!"AuthRequest.saslFinal <{data.size} bytes>"
    | .unsupported code, _ => f!"AuthRequest.unsupported {repr code}"

/-- Decoded PostgreSQL v3.0 backend message. -/
inductive BackendMsg where
  | auth (req : AuthRequest)
  | backendKeyData (pid secretKey : Int32)
  | parameterStatus (name value : String)
  | readyForQuery (status : TxStatus)
  | rowDescription (fields : Array FieldDesc)
  | noData
  | dataRow (cols : Array (Option ByteArray))
  | commandComplete (tag : String)
  | emptyQueryResponse
  | parseComplete
  | bindComplete
  | closeComplete
  | portalSuspended
  | parameterDescription (oids : Array UInt32)
  | errorResponse (fields : PgErrorFields)
  | noticeResponse (fields : PgErrorFields)
  | notificationResponse (notif : PgNotification)
  | unknown (tag : UInt8) (payload : ByteArray)

instance : Repr BackendMsg where
  reprPrec
    | .auth req, _ => f!"BackendMsg.auth ({repr req})"
    | .backendKeyData pid _, _ => f!"BackendMsg.backendKeyData {pid} <redacted>"
    | .parameterStatus k v, _ => f!"BackendMsg.parameterStatus {repr k} {repr v}"
    | .readyForQuery st, _ => f!"BackendMsg.readyForQuery {repr st}"
    | .rowDescription fs, _ => f!"BackendMsg.rowDescription {repr fs}"
    | .noData, _ => "BackendMsg.noData"
    | .dataRow cols, _ => f!"BackendMsg.dataRow <{cols.size} cols>"
    | .commandComplete tag, _ => f!"BackendMsg.commandComplete {repr tag}"
    | .emptyQueryResponse, _ => "BackendMsg.emptyQueryResponse"
    | .parseComplete, _ => "BackendMsg.parseComplete"
    | .bindComplete, _ => "BackendMsg.bindComplete"
    | .closeComplete, _ => "BackendMsg.closeComplete"
    | .portalSuspended, _ => "BackendMsg.portalSuspended"
    | .parameterDescription oids, _ => f!"BackendMsg.parameterDescription {repr oids}"
    | .errorResponse f, _ => f!"BackendMsg.errorResponse {repr f}"
    | .noticeResponse f, _ => f!"BackendMsg.noticeResponse {repr f}"
    | .notificationResponse n, _ => f!"BackendMsg.notificationResponse {repr n}"
    | .unknown tag payload, _ => f!"BackendMsg.unknown {tag} <{payload.size} bytes>"

-- ============================================================================
-- Binary encoding helpers
-- ============================================================================

@[inline] private def pushU16BE (b : ByteArray) (v : UInt16) : ByteArray :=
  b.push (v >>> 8).toUInt8 |>.push v.toUInt8

@[inline] private def pushU32BE (b : ByteArray) (v : UInt32) : ByteArray :=
  b.push (v >>> 24).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push v.toUInt8

@[inline] private def pushCString (b : ByteArray) (s : String) : ByteArray :=
  (b ++ s.toUTF8).push 0

private def frameMsg (tag : UInt8) (body : ByteArray) : ByteArray :=
  let len : UInt32 := (body.size + 4).toUInt32
  let hdr := pushU32BE (ByteArray.emptyWithCapacity (body.size + 5) |>.push tag) len
  hdr ++ body

-- ============================================================================
-- Frontend message encoders
-- ============================================================================

/-- Protocol version 3.0 (`196608 = 0x00030000`). -/
def protocolVersion30 : UInt32 := 0x00030000

/-- PostgreSQL `SSLRequest` magic code (`80877103 = (1234 << 16) | 5679`). -/
def sslRequestCode : UInt32 := 80877103

/-- Response byte returned by PostgreSQL to an `SSLRequest`. -/
inductive SslResponse where
  | accepted -- 'S'
  | rejected -- 'N'
  | unexpected (byte : UInt8)
  deriving Repr, BEq, DecidableEq

def decodeSslResponse (b : UInt8) : SslResponse :=
  match b.toNat with
  | 0x53 => .accepted -- 'S'
  | 0x4E => .rejected -- 'N'
  | _ => .unexpected b

/-- Encode the 8-byte PostgreSQL `SSLRequest` pre-startup message. -/
def encodeSslRequest : ByteArray :=
  pushU32BE (pushU32BE (ByteArray.emptyWithCapacity 8) 8) sslRequestCode

/-- Encode v3.0 `StartupMessage` (no leading type tag byte). -/
def encodeStartup (params : List (String × String)) : ByteArray := Id.run do
  let mut body := pushU32BE ByteArray.empty protocolVersion30
  for (k, v) in params do
    body := pushCString body k
    body := pushCString body v
  body := body.push 0
  let totalLen : UInt32 := (body.size + 4).toUInt32
  return pushU32BE (ByteArray.emptyWithCapacity (body.size + 4)) totalLen ++ body

/-- Encode `PasswordMessage` (`'p'`) for cleartext or MD5 auth. -/
def encodePasswordMessage (password : String) : ByteArray :=
  frameMsg 0x70 (pushCString ByteArray.empty password)

/-- Encode `SASLInitialResponse` (`'p'`) for SCRAM-SHA-256. -/
def encodeSaslInitialResponse (mechanism : String) (initialResponse : ByteArray) : ByteArray :=
  let body := pushCString ByteArray.empty mechanism
  let body := pushU32BE body initialResponse.size.toUInt32
  frameMsg 0x70 (body ++ initialResponse)

/-- Encode `SASLResponse` (`'p'`) for SCRAM-SHA-256 client-final. -/
def encodeSaslResponse (data : ByteArray) : ByteArray :=
  frameMsg 0x70 data

/-- Encode Simple Query (`'Q'`). -/
def encodeQuery (sql : String) : ByteArray :=
  frameMsg 0x51 (pushCString ByteArray.empty sql)

/-- Encode Extended Query `Parse` (`'P'`). -/
def encodeParse (stmtName sql : String) (paramOids : Array UInt32 := #[]) : ByteArray := Id.run do
  let mut body := pushCString (pushCString ByteArray.empty stmtName) sql
  body := pushU16BE body paramOids.size.toUInt16
  for oid in paramOids do
    body := pushU32BE body oid
  return frameMsg 0x50 body

/-- Encode Extended Query `Bind` (`'B'`). All-text parameter/result formats by default. -/
def encodeBind (portalName stmtName : String) (params : Array (Option ByteArray))
    (paramFormats : Array UInt16 := #[]) (resultFormats : Array UInt16 := #[]) : ByteArray := Id.run do
  let mut body := pushCString (pushCString ByteArray.empty portalName) stmtName
  body := pushU16BE body paramFormats.size.toUInt16
  for fmt in paramFormats do
    body := pushU16BE body fmt
  body := pushU16BE body params.size.toUInt16
  for p in params do
    match p with
    | none =>
        body := pushU32BE body 0xFFFFFFFF
    | some bs =>
        body := pushU32BE body bs.size.toUInt32
        body := body ++ bs
  body := pushU16BE body resultFormats.size.toUInt16
  for fmt in resultFormats do
    body := pushU16BE body fmt
  return frameMsg 0x42 body

/-- Encode Extended Query `Describe` (`'D'`). `target` is `'P'` (0x50) or `'S'` (0x53). -/
def encodeDescribe (target : UInt8) (name : String) : ByteArray :=
  frameMsg 0x44 (pushCString (ByteArray.empty.push target) name)

/-- Encode Extended Query `Execute` (`'E'`). `maxRows = 0` means unlimited. -/
def encodeExecute (portalName : String) (maxRows : UInt32 := 0) : ByteArray :=
  frameMsg 0x45 (pushU32BE (pushCString ByteArray.empty portalName) maxRows)

/-- Encode Extended Query `Close` (`'C'`). `target` is `'P'` (0x50) or `'S'` (0x53). -/
def encodeClose (target : UInt8) (name : String) : ByteArray :=
  frameMsg 0x43 (pushCString (ByteArray.empty.push target) name)

/-- Encode Extended Query `Sync` (`'S'`). -/
def encodeSync : ByteArray :=
  frameMsg 0x53 ByteArray.empty

/-- Encode Extended Query `Flush` (`'H'`). -/
def encodeFlush : ByteArray :=
  frameMsg 0x48 ByteArray.empty

/-- Encode `Terminate` (`'X'`). -/
def encodeTerminate : ByteArray :=
  frameMsg 0x58 ByteArray.empty

/-- Encode a complete unnamed Extended Query pipeline (`Parse`, `Bind`,
    `Describe Portal`, `Execute`, `Sync`) as one contiguous buffer so it
    transmits in a single write syscall. -/
def encodeExtendedQuery (sql : String) (params : Array (Option ByteArray))
    (paramOids : Array UInt32 := #[]) : ByteArray :=
  encodeParse "" sql paramOids
    ++ encodeBind "" "" params
    ++ encodeDescribe 0x50 ""
    ++ encodeExecute "" 0
    ++ encodeSync

-- ============================================================================
-- Binary decoding helpers
-- ============================================================================

private structure Cursor where
  data : ByteArray
  pos : Nat

private def Cursor.remaining (c : Cursor) : Nat :=
  c.data.size - c.pos

private def Cursor.readByte (c : Cursor) : Except PgError (UInt8 × Cursor) :=
  if c.pos < c.data.size then
    .ok (c.data.get! c.pos, { c with pos := c.pos + 1 })
  else
    .error (.protocol "unexpected end of message payload reading byte")

private def Cursor.readU16BE (c : Cursor) : Except PgError (UInt16 × Cursor) :=
  if c.pos + 2 ≤ c.data.size then
    let v : UInt16 :=
      ((c.data.get! c.pos).toUInt16 <<< 8) |||
      (c.data.get! (c.pos + 1)).toUInt16
    .ok (v, { c with pos := c.pos + 2 })
  else
    .error (.protocol "unexpected end of message payload reading int16")

private def Cursor.readI16BE (c : Cursor) : Except PgError (Int16 × Cursor) := do
  let (u, c') ← c.readU16BE
  return (u.toInt16, c')

private def Cursor.readU32BE (c : Cursor) : Except PgError (UInt32 × Cursor) :=
  if c.pos + 4 ≤ c.data.size then
    let v : UInt32 :=
      ((c.data.get! c.pos).toUInt32 <<< 24) |||
      ((c.data.get! (c.pos + 1)).toUInt32 <<< 16) |||
      ((c.data.get! (c.pos + 2)).toUInt32 <<< 8) |||
      (c.data.get! (c.pos + 3)).toUInt32
    .ok (v, { c with pos := c.pos + 4 })
  else
    .error (.protocol "unexpected end of message payload reading int32")

private def Cursor.readI32BE (c : Cursor) : Except PgError (Int32 × Cursor) := do
  let (u, c') ← c.readU32BE
  return (u.toInt32, c')

private def Cursor.readBytes (c : Cursor) (n : Nat) : Except PgError (ByteArray × Cursor) :=
  if c.pos + n ≤ c.data.size then
    .ok (c.data.extract c.pos (c.pos + n), { c with pos := c.pos + n })
  else
    .error (.protocol s!"unexpected end of message payload reading {n} bytes")

private def Cursor.readCString (c : Cursor) : Except PgError (String × Cursor) := do
  let mut i := c.pos
  while i < c.data.size && c.data.get! i != 0 do
    i := i + 1
  if i >= c.data.size then
    throw (.protocol "unterminated CString in PostgreSQL message")
  let slice := c.data.extract c.pos i
  let some s := String.fromUTF8? slice
    | throw (.protocol "invalid UTF-8 in PostgreSQL CString")
  return (s, { c with pos := i + 1 })

private def decodeErrorFields (c : Cursor) : Except PgError PgErrorFields := do
  let mut cur := c
  let mut pairs : Array (UInt8 × String) := #[]
  while cur.pos < cur.data.size do
    let (fieldTag, c1) ← cur.readByte
    if fieldTag == 0 then
      break
    let (val, c2) ← c1.readCString
    pairs := pairs.push (fieldTag, val)
    cur := c2
  return PgErrorFields.ofPairs pairs

/-- Decode a single framed PostgreSQL backend message given its 1-byte `tag`
    and its payload bytes (excluding the 4-byte length prefix). -/
def decodeBackendMsg (tag : UInt8) (payload : ByteArray) : Except PgError BackendMsg := do
  let c : Cursor := { data := payload, pos := 0 }
  match tag.toNat with
  | 0x52 => -- 'R' Authentication
      let (code, c1) ← c.readU32BE
      match code.toNat with
      | 0 => return .auth .ok
      | 3 => return .auth .cleartext
      | 5 =>
          let (salt, _) ← c1.readBytes 4
          return .auth (.md5 salt)
      | 10 =>
          let mut cur := c1
          let mut mechs : Array String := #[]
          while cur.pos < cur.data.size do
            let (m, next) ← cur.readCString
            cur := next
            if m.isEmpty then break
            mechs := mechs.push m
          return .auth (.sasl mechs)
      | 11 =>
          let (data, _) ← c1.readBytes c1.remaining
          return .auth (.saslContinue data)
      | 12 =>
          let (data, _) ← c1.readBytes c1.remaining
          return .auth (.saslFinal data)
      | _ =>
          return .auth (.unsupported code)
  | 0x4B => -- 'K' BackendKeyData
      let (pid, c1) ← c.readI32BE
      let (secret, _) ← c1.readI32BE
      return .backendKeyData pid secret
  | 0x53 => -- 'S' ParameterStatus
      let (name, c1) ← c.readCString
      let (value, _) ← c1.readCString
      return .parameterStatus name value
  | 0x5A => -- 'Z' ReadyForQuery
      let (b, _) ← c.readByte
      match b.toNat with
      | 0x49 => return .readyForQuery .idle
      | 0x54 => return .readyForQuery .inTx
      | 0x45 => return .readyForQuery .failedTx
      | _ => throw (.protocol s!"unknown ReadyForQuery tx status byte: {b}")
  | 0x54 => -- 'T' RowDescription
      let (count, c1) ← c.readU16BE
      let mut cur := c1
      let mut fields : Array FieldDesc := Array.mkEmpty count.toNat
      for _ in [:count.toNat] do
        let (name, c2) ← cur.readCString
        let (tableOid, c3) ← c2.readU32BE
        let (columnAttr, c4) ← c3.readI16BE
        let (typeOid, c5) ← c4.readU32BE
        let (typeSize, c6) ← c5.readI16BE
        let (typeModifier, c7) ← c6.readI32BE
        let (formatCode, c8) ← c7.readU16BE
        fields := fields.push {
          name, tableOid, columnAttr, typeOid, typeSize, typeModifier, formatCode
        }
        cur := c8
      return .rowDescription fields
  | 0x6E => return .noData                  -- 'n'
  | 0x44 => -- 'D' DataRow
      let (count, c1) ← c.readU16BE
      let mut cur := c1
      let mut cols : Array (Option ByteArray) := Array.mkEmpty count.toNat
      for _ in [:count.toNat] do
        let (rawLen, c2) ← cur.readU32BE
        if rawLen == 0xFFFFFFFF then
          cols := cols.push none
          cur := c2
        else
          let (bs, c3) ← c2.readBytes rawLen.toNat
          cols := cols.push (some bs)
          cur := c3
      return .dataRow cols
  | 0x43 => -- 'C' CommandComplete
      let (ctag, _) ← c.readCString
      return .commandComplete ctag
  | 0x49 => return .emptyQueryResponse      -- 'I'
  | 0x31 => return .parseComplete           -- '1'
  | 0x32 => return .bindComplete            -- '2'
  | 0x33 => return .closeComplete           -- '3'
  | 0x73 => return .portalSuspended         -- 's'
  | 0x74 => -- 't' ParameterDescription
      let (count, c1) ← c.readU16BE
      let mut cur := c1
      let mut oids : Array UInt32 := Array.mkEmpty count.toNat
      for _ in [:count.toNat] do
        let (oid, c2) ← cur.readU32BE
        oids := oids.push oid
        cur := c2
      return .parameterDescription oids
  | 0x45 => .errorResponse <$> decodeErrorFields c   -- 'E'
  | 0x4E => .noticeResponse <$> decodeErrorFields c  -- 'N'
  | 0x41 => -- 'A' NotificationResponse
      let (pid, c1) ← c.readI32BE
      let (channel, c2) ← c1.readCString
      let (notifPayload, _) ← c2.readCString
      return .notificationResponse { backendPid := pid, channel, payload := notifPayload }
  | _ => return .unknown tag payload

/-- Extract the affected/returned row count from a PostgreSQL `CommandComplete`
    tag such as `"INSERT 0 1"`, `"UPDATE 3"`, `"DELETE 2"`, `"SELECT 5"`. -/
def parseCommandTagRows (tag : String) : Nat :=
  let parts := tag.splitOn " "
  match parts.getLast? with
  | some last => last.toNat?.getD 0
  | none => 0

-- ============================================================================
-- Buffered wire reader
-- ============================================================================

private structure ReadBuf where
  data : ByteArray := ByteArray.empty
  pos : Nat := 0

private def concatByteArrays (chunks : Array ByteArray) : ByteArray := Id.run do
  let mut total := 0
  for c in chunks do total := total + c.size
  let mut out := ByteArray.emptyWithCapacity total
  for c in chunks do out := out ++ c
  return out

/-- Hard ceiling for any single PostgreSQL protocol message (the server's own
    `MaxAllocSize` is 1 GiB - 1). -/
def maxProtocolMessageBytes : Nat := 0x3FFFFFFF

/-- Default ceiling for backend messages accepted by `WireConn`. -/
def defaultMaxBackendMessageBytes : Nat := 64 * 1024 * 1024

/-- Decode the 5-byte backend frame header (`tag`, big-endian `Int32` length that
    includes itself). Rejects lengths below 4, negative lengths (high bit set),
    and lengths above `maxBytes` *before* any payload is buffered. Returns the
    tag and the payload length. -/
def decodeFrameHeader (hdr : ByteArray) (maxBytes : Nat := defaultMaxBackendMessageBytes) :
    Except PgError (UInt8 × Nat) := do
  if hdr.size != 5 then
    throw (.protocol s!"PostgreSQL frame header must be 5 bytes, got {hdr.size}")
  let tag := hdr.get! 0
  let len : Nat :=
    ((hdr.get! 1).toNat <<< 24) ||| ((hdr.get! 2).toNat <<< 16) |||
    ((hdr.get! 3).toNat <<< 8) ||| (hdr.get! 4).toNat
  let cap := min maxBytes maxProtocolMessageBytes
  if len ≥ 0x80000000 then
    throw (.protocol s!"negative PostgreSQL frame length (tag {tag})")
  if len < 4 || len > cap then
    throw (.protocol s!"invalid or oversized PostgreSQL frame ({len} bytes, tag {tag})")
  return (tag, len - 4)

/-- Total encoded size check for frontend messages: refuse anything the server
    would reject anyway, and anything whose `UInt32` length prefix would wrap. -/
def checkFrontendSize (bytes : Nat) : Except PgError Unit :=
  if bytes > maxProtocolMessageBytes then
    .error (.config s!"PostgreSQL message of {bytes} bytes exceeds the 1 GiB protocol limit")
  else .ok ()

/-- Buffered PostgreSQL v3.0 wire stream over a `Transport`. -/
structure WireConn where
  transport : Transport
  private readBuf : IO.Ref ReadBuf
  private pendingFrame : IO.Ref (Option (UInt8 × Nat))
  /-- Largest backend message accepted before the stream is declared corrupt. -/
  maxFrameBytes : Nat := defaultMaxBackendMessageBytes

def WireConn.new (transport : Transport) (maxFrameBytes : Nat := defaultMaxBackendMessageBytes) :
    IO WireConn := do
  let readBuf ← IO.mkRef {}
  let pendingFrame ← IO.mkRef none
  return { transport, readBuf, pendingFrame, maxFrameBytes }

def WireConn.send (w : WireConn) (bytes : ByteArray) : IO (Except PgError Unit) :=
  w.transport.send bytes

def WireConn.hasBufferedData (w : WireConn) : IO Bool := do
  let rb ← w.readBuf.get
  return rb.pos < rb.data.size

private def WireConn.readExactWith (w : WireConn) (n : Nat)
    (wait : IO (Except PgError Bool)) : IO (Except PgError (Option ByteArray)) := do
  if n == 0 then return .ok (some ByteArray.empty)
  let rb ← w.readBuf.get
  let avail := rb.data.size - rb.pos
  if avail >= n then
    let out := rb.data.extract rb.pos (rb.pos + n)
    let nextPos := rb.pos + n
    if nextPos == rb.data.size then
      w.readBuf.set {}
    else
      w.readBuf.set { rb with pos := nextPos }
    return .ok (some out)
  let mut chunks : Array ByteArray := #[]
  let mut collected := 0
  if avail > 0 then
    chunks := chunks.push (rb.data.extract rb.pos rb.data.size)
    collected := avail
  w.readBuf.set {}
  while collected < n do
    match ← wait with
    | .error e => return .error e
    | .ok false =>
        w.readBuf.set { data := concatByteArrays chunks }
        return .ok none
    | .ok true => pure ()
    match ← w.transport.recv 65536 with
    | .error e => return .error e
    | .ok none => return .error (.transport "unexpected EOF from PostgreSQL server")
    | .ok (some chunk) =>
        if chunk.isEmpty then
          return .error (.transport "unexpected empty read (EOF) from PostgreSQL server")
        chunks := chunks.push chunk
        collected := collected + chunk.size
  let combined := concatByteArrays chunks
  let out := combined.extract 0 n
  if n < combined.size then
    w.readBuf.set { data := combined, pos := n }
  return .ok (some out)

/-- Read a backend message, preserving incomplete frames across timeouts. The
    readiness check runs before each socket read. -/
def WireConn.readMessageWith (w : WireConn) (wait : IO (Except PgError Bool)) :
    IO (Except PgError (Option BackendMsg)) := do
  let frame ← match ← w.pendingFrame.get with
    | some frame => pure frame
    | none =>
      let hdr ← match ← w.readExactWith 5 wait with
        | .ok (some bs) => pure bs
        | .ok none => return .ok none
        | .error e => return .error e
      let frame ← match decodeFrameHeader hdr w.maxFrameBytes with
        | .ok frame => pure frame
        | .error e => return .error e
      w.pendingFrame.set (some frame)
      pure frame
  match ← w.readExactWith frame.2 wait with
  | .ok (some payload) =>
      w.pendingFrame.set none
      return some <$> decodeBackendMsg frame.1 payload
  | .ok none => return .ok none
  | .error e => return .error e

/-- Read exactly `n` bytes from the buffered stream. -/
def WireConn.readExact (w : WireConn) (n : Nat) : IO (Except PgError ByteArray) := do
  match ← w.readExactWith n (pure (.ok true)) with
  | .ok (some bytes) => return .ok bytes
  | .ok none => return .error (.transport "PostgreSQL read cancelled")
  | .error e => return .error e

/-- Read and decode the next backend message from the stream. -/
def WireConn.readMessage (w : WireConn) : IO (Except PgError BackendMsg) := do
  match ← w.readMessageWith (pure (.ok true)) with
  | .ok (some msg) => return .ok msg
  | .ok none => return .error (.transport "PostgreSQL read cancelled")
  | .error e => return .error e

end LeanDb.Postgres
