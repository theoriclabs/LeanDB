import LeanDb.Scalars

namespace LeanDb.Postgres.Crypto

abbrev toHex := LeanDb.Data.bytesToHex
abbrev fromHex := LeanDb.Data.hexToBytes

-- ============================================================================
-- Base64 (RFC 4648)
-- ============================================================================

def base64Encode (data : ByteArray) : String :=
  let s := (LeanDb.Data.base64UrlEncode data).replace "-" "+" |>.replace "_" "/"
  match s.length % 4 with | 2 => s ++ "==" | 3 => s ++ "=" | _ => s

def base64Decode (s : String) : Except String ByteArray := do
  let n := s.utf8ByteSize
  if n % 4 != 0 then throw s!"invalid base64 length: {n}"
  LeanDb.Data.base64UrlDecode s

def constantTimeEq (a b : ByteArray) : Bool := Id.run do
  if a.size != b.size then return false
  let mut diff : UInt8 := 0
  for i in [:a.size] do diff := diff ||| (a.get! i ^^^ b.get! i)
  return diff == 0

def xorBytes (a b : ByteArray) : ByteArray := Id.run do
  let n := min a.size b.size
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do out := out.push (a.get! i ^^^ b.get! i)
  return out

@[inline] private def rotl32 (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))
@[inline] private def readUInt32LE (bs : ByteArray) (off : Nat) : UInt32 :=
  (bs.get! off).toUInt32 ||| ((bs.get! (off + 1)).toUInt32 <<< 8) ||| ((bs.get! (off + 2)).toUInt32 <<< 16) ||| ((bs.get! (off + 3)).toUInt32 <<< 24)
@[inline] private def pushUInt32BE (bs : ByteArray) (v : UInt32) : ByteArray :=
  bs.push (v >>> 24).toUInt8 |>.push (v >>> 16).toUInt8 |>.push (v >>> 8).toUInt8 |>.push v.toUInt8
@[inline] private def pushUInt32LE (bs : ByteArray) (v : UInt32) : ByteArray :=
  bs.push v.toUInt8 |>.push (v >>> 8).toUInt8 |>.push (v >>> 16).toUInt8 |>.push (v >>> 24).toUInt8

-- ============================================================================
-- SHA-256 & HMAC-SHA-256 (reusing `LeanDb.Data.sha256` — single source of truth)
-- ============================================================================

abbrev sha256 := LeanDb.Data.sha256Bytes

def sha256Hex (data : ByteArray) : String :=
  toHex (sha256 data)

private def hmacPads (key : ByteArray) : ByteArray × ByteArray := Id.run do
  let k := if key.size > 64 then sha256 key else key
  let mut ipad := ByteArray.emptyWithCapacity 64
  let mut opad := ByteArray.emptyWithCapacity 64
  for i in [:64] do
    let kb : UInt8 := if i < k.size then k.get! i else 0
    ipad := ipad.push (kb ^^^ 0x36)
    opad := opad.push (kb ^^^ 0x5c)
  return (ipad, opad)

def hmacSha256 (key msg : ByteArray) : ByteArray :=
  let (ipad, opad) := hmacPads key
  sha256 (opad ++ sha256 (ipad ++ msg))

def pbkdf2HmacSha256 (password salt : ByteArray) (iterations dkLen : Nat) : ByteArray := Id.run do
  if iterations == 0 || dkLen == 0 then return ByteArray.empty
  let (ipad, opad) := hmacPads password
  let hmac (m : ByteArray) := sha256 (opad ++ sha256 (ipad ++ m))
  let blocks := (dkLen + 31) / 32
  let mut out := ByteArray.emptyWithCapacity (blocks * 32)
  for blkIdx in [1:blocks + 1] do
    let seed := pushUInt32BE salt blkIdx.toUInt32
    let mut u := hmac seed
    let mut acc := u
    for _ in [1:iterations] do
      u := hmac u
      acc := xorBytes acc u
    out := out ++ acc
  return out.extract 0 dkLen

-- ============================================================================
-- MD5 (RFC 1321) — legacy PostgreSQL AuthenticationMD5Password
-- ============================================================================

private def md5S : Array UInt32 := #[
  7, 12, 17, 22,  7, 12, 17, 22,  7, 12, 17, 22,  7, 12, 17, 22,
  5,  9, 14, 20,  5,  9, 14, 20,  5,  9, 14, 20,  5,  9, 14, 20,
  4, 11, 16, 23,  4, 11, 16, 23,  4, 11, 16, 23,  4, 11, 16, 23,
  6, 10, 15, 21,  6, 10, 15, 21,  6, 10, 15, 21,  6, 10, 15, 21
]

private def md5K : Array UInt32 := #[
  0xd76aa478, 0xe8c7b756, 0x242070db, 0xc1bdceee, 0xf57c0faf, 0x4787c62a, 0xa8304613, 0xfd469501,
  0x698098d8, 0x8b44f7af, 0xffff5bb1, 0x895cd7be, 0x6b901122, 0xfd987193, 0xa679438e, 0x49b40821,
  0xf61e2562, 0xc040b340, 0x265e5a51, 0xe9b6c7aa, 0xd62f105d, 0x02441453, 0xd8a1e681, 0xe7d3fbc8,
  0x21e1cde6, 0xc33707d6, 0xf4d50d87, 0x455a14ed, 0xa9e3e905, 0xfcefa3f8, 0x676f02d9, 0x8d2a4c8a,
  0xfffa3942, 0x8771f681, 0x6d9d6122, 0xfde5380c, 0xa4beea44, 0x4bdecfa9, 0xf6bb4b60, 0xbebfbc70,
  0x289b7ec6, 0xeaa127fa, 0xd4ef3085, 0x04881d05, 0xd9d4d039, 0xe6db99e5, 0x1fa27cf8, 0xc4ac5665,
  0xf4292244, 0x432aff97, 0xab9423a7, 0xfc93a039, 0x655b59c3, 0x8f0ccc92, 0xffeff47d, 0x85845dd1,
  0x6fa87e4f, 0xfe2ce6e0, 0xa3014314, 0x4e0811a1, 0xf7537e82, 0xbd3af235, 0x2ad7d2bb, 0xeb86d391
]

/-- Compute the 16-byte MD5 digest of `data` (RFC 1321). -/
def md5 (data : ByteArray) : ByteArray := Id.run do
  let n := data.size
  let rem := n % 64
  let padZeros := if rem < 56 then 55 - rem else 119 - rem
  let mut msg := ByteArray.emptyWithCapacity (n + 1 + padZeros + 8)
  msg := msg ++ data
  msg := msg.push 0x80
  for _ in [:padZeros] do
    msg := msg.push 0x00
  let bitLen : UInt64 := n.toUInt64 * 8
  msg := pushUInt32LE msg bitLen.toUInt32
  msg := pushUInt32LE msg (bitLen >>> 32).toUInt32
  let mut a0 : UInt32 := 0x67452301
  let mut b0 : UInt32 := 0xefcdab89
  let mut c0 : UInt32 := 0x98badcfe
  let mut d0 : UInt32 := 0x10325476
  let mut off := 0
  while off < msg.size do
    let mut m : Array UInt32 := Array.mkEmpty 16
    for j in [:16] do
      m := m.push (readUInt32LE msg (off + j * 4))
    let mut a := a0
    let mut b := b0
    let mut c := c0
    let mut d := d0
    for i in [:64] do
      let (f, g) : UInt32 × Nat :=
        if i < 16 then
          ((b &&& c) ||| ((~~~b) &&& d), i)
        else if i < 32 then
          ((d &&& b) ||| ((~~~d) &&& c), (5 * i + 1) % 16)
        else if i < 48 then
          (b ^^^ c ^^^ d, (3 * i + 5) % 16)
        else
          (c ^^^ (b ||| (~~~d)), (7 * i) % 16)
      let tmp := d
      d := c
      c := b
      b := b + rotl32 (a + f + md5K[i]! + m[g]!) md5S[i]!
      a := tmp
    a0 := a0 + a
    b0 := b0 + b
    c0 := c0 + c
    d0 := d0 + d
    off := off + 64
  let mut out := ByteArray.emptyWithCapacity 16
  out := pushUInt32LE out a0
  out := pushUInt32LE out b0
  out := pushUInt32LE out c0
  out := pushUInt32LE out d0
  return out

/-- Compute the lowercase hex MD5 digest of `data`. -/
def md5Hex (data : ByteArray) : String :=
  toHex (md5 data)

/-- PostgreSQL MD5 password authentication payload:
    `"md5" ++ md5Hex(md5Hex(password ++ user) ++ salt)`. -/
def pgMd5Password (user password : String) (salt : ByteArray) : String :=
  let inner := md5Hex (password ++ user).toUTF8
  "md5" ++ md5Hex (inner.toUTF8 ++ salt)

-- ============================================================================
-- SCRAM-SHA-256 (RFC 5802 / RFC 7677)
-- ============================================================================

private def escapeScramName (name : String) : String :=
  name.foldl (init := "") fun acc c =>
    if c == '=' then acc ++ "=3D"
    else if c == ',' then acc ++ "=2C"
    else acc.push c

/-- Client state after generating the SCRAM-SHA-256 client-first message. -/
structure ScramClientState where
  password : String
  clientNonce : String
  clientFirstBare : String

instance : Repr ScramClientState where
  reprPrec _ _ := "ScramClientState(<redacted>)"

/-- Client state after generating the SCRAM-SHA-256 client-final message,
    holding the expected server signature to verify on `AuthenticationSASLFinal`. -/
structure ScramFinalState where
  expectedServerSignature : ByteArray

instance : Repr ScramFinalState where
  reprPrec s _ := f!"ScramFinalState.mk <{s.expectedServerSignature.size} bytes>"

/-- Generate a 24-character base64 CSPRNG nonce (18 random bytes) for SCRAM. -/
def generateScramNonce : IO String := do
  let bytes ← IO.getRandomBytes 18
  return base64Encode bytes

/-- Step 1 of SCRAM-SHA-256: build `client-first-message` (`n,,n=<user>,r=<nonce>`). -/
def scramClientFirst (user password nonce : String) : ScramClientState × String :=
  let bare := s!"n={escapeScramName user},r={nonce}"
  let st : ScramClientState := { password, clientNonce := nonce, clientFirstBare := bare }
  (st, "n,," ++ bare)

/-- Parse comma-separated `k=v` SCRAM attributes. -/
private def parseScramAttrs (msg : String) : Except String (Array (String × String)) := do
  let mut attrs : Array (String × String) := #[]
  for part in msg.splitOn "," do
    if part.isEmpty then
      throw "empty attribute in SCRAM message"
    let chars := part.toList
    match chars with
    | k :: '=' :: rest =>
        let key := String.singleton k
        if attrs.any (fun attr => attr.1 == key) then
          throw "duplicate SCRAM attribute"
        if k == 'm' then
          throw "unsupported mandatory SCRAM extension"
        attrs := attrs.push (key, String.ofList rest)
    | _ =>
        throw s!"malformed SCRAM attribute: {part}"
  return attrs

private def findScramAttr? (attrs : Array (String × String)) (key : String) : Option String :=
  (attrs.find? (fun (k, _) => k == key)).map Prod.snd

/-- Step 2 of SCRAM-SHA-256: process `server-first-message`, derive `SaltedPassword`,
    compute `ClientProof` and expected `ServerSignature`, and produce `client-final-message`. -/
def scramClientFinal (st : ScramClientState) (serverFirst : String) :
    Except String (ScramFinalState × String) := do
  let attrs ← parseScramAttrs serverFirst
  let some serverNonce := findScramAttr? attrs "r"
    | throw "SCRAM server-first missing nonce (r=)"
  let some saltB64 := findScramAttr? attrs "s"
    | throw "SCRAM server-first missing salt (s=)"
  let some iterStr := findScramAttr? attrs "i"
    | throw "SCRAM server-first missing iteration count (i=)"
  if !serverNonce.startsWith st.clientNonce || serverNonce.length ≤ st.clientNonce.length then
    throw "SCRAM server nonce does not extend client nonce"
  let salt ← base64Decode saltB64
  if salt.isEmpty then
    throw "SCRAM salt must not be empty"
  let some iterations := iterStr.toNat?
    | throw s!"SCRAM invalid iteration count: {iterStr}"
  if iterations == 0 || iterations > 1000000 then
    throw "SCRAM iteration count outside the supported range 1–1000000"
  let saltedPassword := pbkdf2HmacSha256 st.password.toUTF8 salt iterations 32
  let clientKey := hmacSha256 saltedPassword "Client Key".toUTF8
  let storedKey := sha256 clientKey
  let clientFinalWithoutProof := s!"c={base64Encode "n,,".toUTF8},r={serverNonce}"
  let authMessage := s!"{st.clientFirstBare},{serverFirst},{clientFinalWithoutProof}"
  let clientSignature := hmacSha256 storedKey authMessage.toUTF8
  let clientProof := xorBytes clientKey clientSignature
  let serverKey := hmacSha256 saltedPassword "Server Key".toUTF8
  let expectedServerSignature := hmacSha256 serverKey authMessage.toUTF8
  let clientFinalMsg := s!"{clientFinalWithoutProof},p={base64Encode clientProof}"
  return ({ expectedServerSignature }, clientFinalMsg)

/-- Step 3 of SCRAM-SHA-256: verify the server's `v=<sig>` proof in constant time. -/
def scramVerifyServerFinal (st : ScramFinalState) (serverFinal : String) : Except String Unit := do
  let attrs ← parseScramAttrs serverFinal
  if let some err := findScramAttr? attrs "e" then
    throw s!"SCRAM server rejected authentication: {err}"
  let some sigB64 := findScramAttr? attrs "v"
    | throw "SCRAM server-final missing verifier (v=)"
  let sig ← base64Decode sigB64
  if !constantTimeEq sig st.expectedServerSignature then
    throw "SCRAM server signature verification failed"
  return ()

end LeanDb.Postgres.Crypto
