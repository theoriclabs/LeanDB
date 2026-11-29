namespace LeanDb.Postgres.Crypto

/-! # Pure Lean cryptographic primitives for PostgreSQL authentication

Zero-dependency implementations of:
- Hex encoding/decoding
- Base64 encoding/decoding (RFC 4648)
- SHA-256 (FIPS 180-4) with incremental block state
- HMAC-SHA-256 (RFC 2104) with precomputed key state
- PBKDF2-HMAC-SHA-256 (RFC 2898 / RFC 5802 `Hi`)
- MD5 (RFC 1321) + PostgreSQL `md5` password hash
- SCRAM-SHA-256 client authentication state machine (RFC 5802 / RFC 7677)
-/

-- ============================================================================
-- Hex utilities
-- ============================================================================

private def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat)
  else Char.ofNat (87 + n.toNat)

private def hexVal? (c : UInt8) : Option UInt8 :=
  if 48 ≤ c && c ≤ 57 then some (c - 48)
  else if 97 ≤ c && c ≤ 102 then some (c - 87)
  else if 65 ≤ c && c ≤ 70 then some (c - 55)
  else none

/-- Lowercase hexadecimal encoding of a `ByteArray`. -/
def toHex (bs : ByteArray) : String := Id.run do
  let mut out : Array Char := Array.mkEmpty (bs.size * 2)
  for i in [:bs.size] do
    let b := bs.get! i
    out := out.push (hexDigit (b >>> 4))
    out := out.push (hexDigit (b &&& 0x0F))
  return String.ofList out.toList

/-- Decode an even-length hexadecimal string (upper or lower case) to bytes. -/
def fromHex (s : String) : Except String ByteArray := do
  let bytes := s.toUTF8
  if bytes.size % 2 != 0 then
    throw s!"invalid hex string: odd length ({bytes.size})"
  let mut out := ByteArray.emptyWithCapacity (bytes.size / 2)
  let mut i := 0
  while i < bytes.size do
    let some hi := hexVal? (bytes.get! i)
      | throw s!"invalid hex character at offset {i}"
    let some lo := hexVal? (bytes.get! (i + 1))
      | throw s!"invalid hex character at offset {i + 1}"
    out := out.push ((hi <<< 4) ||| lo)
    i := i + 2
  return out

-- ============================================================================
-- Base64 (RFC 4648)
-- ============================================================================

private def b64Table : ByteArray :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toUTF8

private def b64DecodeByte? (b : UInt8) : Option UInt8 :=
  if 65 ≤ b && b ≤ 90 then some (b - 65)        -- 'A'..'Z'
  else if 97 ≤ b && b ≤ 122 then some (b - 71)   -- 'a'..'z' (26..51)
  else if 48 ≤ b && b ≤ 57 then some (b + 4)     -- '0'..'9' (52..61)
  else if b == 43 then some 62                   -- '+'
  else if b == 47 then some 63                   -- '/'
  else none

/-- Standard RFC 4648 Base64 encoding with `'='` padding. -/
def base64Encode (data : ByteArray) : String := Id.run do
  let n := data.size
  if n == 0 then return ""
  let mut out := ByteArray.emptyWithCapacity (((n + 2) / 3) * 4)
  let mut i := 0
  while i + 3 ≤ n do
    let b0 := data.get! i
    let b1 := data.get! (i + 1)
    let b2 := data.get! (i + 2)
    out := out.push (b64Table.get! (b0 >>> 2).toNat)
    out := out.push (b64Table.get! (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)).toNat)
    out := out.push (b64Table.get! (((b1 &&& 0x0F) <<< 2) ||| (b2 >>> 6)).toNat)
    out := out.push (b64Table.get! (b2 &&& 0x3F).toNat)
    i := i + 3
  let rem := n - i
  if rem == 1 then
    let b0 := data.get! i
    out := out.push (b64Table.get! (b0 >>> 2).toNat)
    out := out.push (b64Table.get! ((b0 &&& 0x03) <<< 4).toNat)
    out := out.push 61 -- '='
    out := out.push 61 -- '='
  else if rem == 2 then
    let b0 := data.get! i
    let b1 := data.get! (i + 1)
    out := out.push (b64Table.get! (b0 >>> 2).toNat)
    out := out.push (b64Table.get! (((b0 &&& 0x03) <<< 4) ||| (b1 >>> 4)).toNat)
    out := out.push (b64Table.get! ((b1 &&& 0x0F) <<< 2).toNat)
    out := out.push 61 -- '='
  return String.fromUTF8! out

/-- Standard RFC 4648 Base64 decoding. -/
def base64Decode (s : String) : Except String ByteArray := do
  let bytes := s.toUTF8
  let n := bytes.size
  if n == 0 then return ByteArray.empty
  if n % 4 != 0 then
    throw s!"invalid base64 length: {n}"
  let mut out := ByteArray.emptyWithCapacity ((n / 4) * 3)
  let mut i := 0
  while i < n do
    let c0 := bytes.get! i
    let c1 := bytes.get! (i + 1)
    let c2 := bytes.get! (i + 2)
    let c3 := bytes.get! (i + 3)
    let some v0 := b64DecodeByte? c0 | throw s!"invalid base64 byte at {i}"
    let some v1 := b64DecodeByte? c1 | throw s!"invalid base64 byte at {i + 1}"
    if c2 == 61 then -- '=='
      if c3 != 61 || i + 4 != n then
        throw s!"invalid base64 padding at {i + 2}"
      out := out.push ((v0 <<< 2) ||| (v1 >>> 4))
    else if c3 == 61 then -- '='
      if i + 4 != n then
        throw s!"invalid base64 padding at {i + 3}"
      let some v2 := b64DecodeByte? c2 | throw s!"invalid base64 byte at {i + 2}"
      out := out.push ((v0 <<< 2) ||| (v1 >>> 4))
      out := out.push (((v1 &&& 0x0F) <<< 4) ||| (v2 >>> 2))
    else
      let some v2 := b64DecodeByte? c2 | throw s!"invalid base64 byte at {i + 2}"
      let some v3 := b64DecodeByte? c3 | throw s!"invalid base64 byte at {i + 3}"
      out := out.push ((v0 <<< 2) ||| (v1 >>> 4))
      out := out.push (((v1 &&& 0x0F) <<< 4) ||| (v2 >>> 2))
      out := out.push (((v2 &&& 0x03) <<< 6) ||| v3)
    i := i + 4
  return out

-- ============================================================================
-- Byte utilities
-- ============================================================================

/-- Constant-time equality check over two byte arrays. -/
def constantTimeEq (a b : ByteArray) : Bool := Id.run do
  if a.size != b.size then return false
  let mut diff : UInt8 := 0
  for i in [:a.size] do
    diff := diff ||| (a.get! i ^^^ b.get! i)
  return diff == 0

/-- Bytewise XOR of two equal-length `ByteArray`s. -/
def xorBytes (a b : ByteArray) : ByteArray := Id.run do
  let n := min a.size b.size
  let mut out := ByteArray.emptyWithCapacity n
  for i in [:n] do
    out := out.push (a.get! i ^^^ b.get! i)
  return out

@[inline] private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def rotl32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> (32 - n))

@[inline] private def readUInt32BE (bs : ByteArray) (off : Nat) : UInt32 :=
  ((bs.get! off).toUInt32 <<< 24) |||
  ((bs.get! (off + 1)).toUInt32 <<< 16) |||
  ((bs.get! (off + 2)).toUInt32 <<< 8) |||
  (bs.get! (off + 3)).toUInt32

@[inline] private def readUInt32LE (bs : ByteArray) (off : Nat) : UInt32 :=
  (bs.get! off).toUInt32 |||
  ((bs.get! (off + 1)).toUInt32 <<< 8) |||
  ((bs.get! (off + 2)).toUInt32 <<< 16) |||
  ((bs.get! (off + 3)).toUInt32 <<< 24)

@[inline] private def pushUInt32BE (bs : ByteArray) (v : UInt32) : ByteArray :=
  bs.push (v >>> 24).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push v.toUInt8

@[inline] private def pushUInt32LE (bs : ByteArray) (v : UInt32) : ByteArray :=
  bs.push v.toUInt8
    |>.push (v >>> 8).toUInt8
    |>.push (v >>> 16).toUInt8
    |>.push (v >>> 24).toUInt8

-- ============================================================================
-- SHA-256 (FIPS 180-4)
-- ============================================================================

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private structure Sha256State where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  h5 : UInt32
  h6 : UInt32
  h7 : UInt32

private def sha256Init : Sha256State := {
  h0 := 0x6a09e667, h1 := 0xbb67ae85, h2 := 0x3c6ef372, h3 := 0xa54ff53a
  h4 := 0x510e527f, h5 := 0x9b05688c, h6 := 0x1f83d9ab, h7 := 0x5be0cd19
}

private def sha256Compress (st : Sha256State) (block : ByteArray) (off : Nat) : Sha256State := Id.run do
  let mut w : Array UInt32 := Array.replicate 64 0
  for i in [:16] do
    w := w.set! i (readUInt32BE block (off + i * 4))
  for i in [16:64] do
    let w15 := w[i - 15]!
    let w2 := w[i - 2]!
    let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
    let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
    w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := st.h0
  let mut b := st.h1
  let mut c := st.h2
  let mut d := st.h3
  let mut e := st.h4
  let mut f := st.h5
  let mut g := st.h6
  let mut h := st.h7
  for i in [:64] do
    let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let temp1 := h + s1 + ch + sha256K[i]! + w[i]!
    let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let temp2 := s0 + maj
    h := g
    g := f
    f := e
    e := d + temp1
    d := c
    c := b
    b := a
    a := temp1 + temp2
  return {
    h0 := st.h0 + a, h1 := st.h1 + b, h2 := st.h2 + c, h3 := st.h3 + d
    h4 := st.h4 + e, h5 := st.h5 + f, h6 := st.h6 + g, h7 := st.h7 + h
  }

private def sha256Finish (st : Sha256State) (tail : ByteArray) (totalBytes : UInt64) : ByteArray := Id.run do
  let rem := tail.size
  let paddedLen := if rem + 9 ≤ 64 then 64 else 128
  let mut buf := ByteArray.emptyWithCapacity paddedLen
  for i in [:rem] do
    buf := buf.push (tail.get! i)
  buf := buf.push 0x80
  while buf.size < paddedLen - 8 do
    buf := buf.push 0x00
  let bitLen := totalBytes * 8
  buf := pushUInt32BE buf (bitLen >>> 32).toUInt32
  buf := pushUInt32BE buf bitLen.toUInt32
  let mut cur := st
  let mut off := 0
  while off < paddedLen do
    cur := sha256Compress cur buf off
    off := off + 64
  let mut out := ByteArray.emptyWithCapacity 32
  out := pushUInt32BE out cur.h0
  out := pushUInt32BE out cur.h1
  out := pushUInt32BE out cur.h2
  out := pushUInt32BE out cur.h3
  out := pushUInt32BE out cur.h4
  out := pushUInt32BE out cur.h5
  out := pushUInt32BE out cur.h6
  out := pushUInt32BE out cur.h7
  return out

private def sha256FromState (init : Sha256State) (prefixBytes : UInt64) (data : ByteArray) :
    ByteArray := Id.run do
  let mut st := init
  let mut off := 0
  let n := data.size
  while off + 64 ≤ n do
    st := sha256Compress st data off
    off := off + 64
  let tail := data.extract off n
  return sha256Finish st tail (prefixBytes + n.toUInt64)

/-- Compute the 32-byte SHA-256 digest of `data`. -/
def sha256 (data : ByteArray) : ByteArray :=
  sha256FromState sha256Init 0 data

/-- Compute the lowercase hex SHA-256 digest of `data`. -/
def sha256Hex (data : ByteArray) : String :=
  toHex (sha256 data)

-- ============================================================================
-- HMAC-SHA-256 (RFC 2104) & PBKDF2-HMAC-SHA-256 (RFC 2898)
-- ============================================================================

private structure HmacSha256Ctx where
  innerState : Sha256State
  outerState : Sha256State

private def hmacSha256Init (key : ByteArray) : HmacSha256Ctx := Id.run do
  let k := if key.size > 64 then sha256 key else key
  let mut ipad := ByteArray.emptyWithCapacity 64
  let mut opad := ByteArray.emptyWithCapacity 64
  for i in [:64] do
    let kb : UInt8 := if i < k.size then k.get! i else 0
    ipad := ipad.push (kb ^^^ 0x36)
    opad := opad.push (kb ^^^ 0x5c)
  return {
    innerState := sha256Compress sha256Init ipad 0
    outerState := sha256Compress sha256Init opad 0
  }

@[inline] private def hmacSha256Run (ctx : HmacSha256Ctx) (msg : ByteArray) : ByteArray :=
  let inner := sha256FromState ctx.innerState 64 msg
  sha256FromState ctx.outerState 64 inner

/-- Compute the 32-byte HMAC-SHA-256 of `msg` under `key`. -/
def hmacSha256 (key msg : ByteArray) : ByteArray :=
  hmacSha256Run (hmacSha256Init key) msg

/-- Compute PBKDF2-HMAC-SHA-256 (RFC 2898). Uses precomputed HMAC key states
    so 4096-iteration SCRAM handshakes execute in ~2 compressions per round. -/
def pbkdf2HmacSha256 (password salt : ByteArray) (iterations dkLen : Nat) : ByteArray := Id.run do
  if iterations == 0 || dkLen == 0 then return ByteArray.empty
  let ctx := hmacSha256Init password
  let blocks := (dkLen + 31) / 32
  let mut out := ByteArray.emptyWithCapacity (blocks * 32)
  for blkIdx in [1:blocks + 1] do
    let mut seed := ByteArray.emptyWithCapacity (salt.size + 4)
    seed := seed ++ salt
    seed := pushUInt32BE seed blkIdx.toUInt32
    let mut u := hmacSha256Run ctx seed
    let mut acc := u
    for _ in [1:iterations] do
      u := hmacSha256Run ctx u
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
