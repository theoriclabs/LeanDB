import TestsEngine.Cli

/-! Stdio line transport, WAL open, host spec and port parsing, and the client's
response-line guard. -/

open LeanDb

private def lineStream (s : String) : IO (IO.Ref IO.FS.Stream.Buffer) := do
  IO.mkRef { data := s.toUTF8, pos := 0 }

def testStdioLineCap : IO Unit := do
  -- ordinary lines, then EOF
  let buf ← lineStream "ping\npong\n"
  let r ← Cli.LineReader.new (IO.FS.Stream.ofBuffer buf)
  check ((← r.next) matches .line "ping") "first line"
  check ((← r.next) matches .line "pong") "second line (pushback survives the chunk boundary)"
  check ((← r.next) matches .eof) "eof after the last newline"
  -- EOF right after bytes: the unterminated line is still delivered
  let buf ← lineStream "tail"
  let r ← Cli.LineReader.new (IO.FS.Stream.ofBuffer buf)
  check ((← r.next) matches .line "tail") "unterminated final line"
  -- over the budget: drained, not buffered; the next line still reads
  let buf ← lineStream "abcdef\nok\n"
  let r ← Cli.LineReader.new (IO.FS.Stream.ofBuffer buf) 3
  check ((← r.next) matches .tooLong) "a line beyond the budget is refused"
  check ((← r.next) matches .line "ok") "the next line still reads"
  -- exactly at the budget is accepted
  let buf ← lineStream "abcd\n"
  let r ← Cli.LineReader.new (IO.FS.Stream.ofBuffer buf) 4
  check ((← r.next) matches .line "abcd") "a line at the budget reads"

private def walDbPath : System.FilePath := ".lake" / "leandb_test_wal.sqlite"

def testWalOpen : IO Unit := do
  if ← walDbPath.pathExists then IO.FS.removeFile walDbPath
  let conn ← expectOk (← openDb walDbPath schema) "open sets WAL"
  let stmt ← conn.raw.prepare "PRAGMA journal_mode"
  discard <| stmt.step
  check (((← stmt.columnText 0).toLower) == "wal") "open enables WAL"
  let timeout ← conn.raw.prepare "PRAGMA busy_timeout"
  discard <| timeout.step
  check ((← timeout.columnInt64 0) == 5000) "open sets busy_timeout"

def testStdioInvalidUtf8 : IO Unit := do
  -- #57: a request line whose bytes are not valid UTF-8 used to decode to
  -- "" and be skipped silently — the peer waited forever for a response.
  -- It now surfaces as its own `StdLine` case; only genuinely empty lines
  -- stay silent.
  let bad : ByteArray := (ByteArray.empty.push 0xFF).push 0xFE
  let buf ← IO.mkRef { data := bad ++ "\n\n[\"version\"]\n".toUTF8, pos := 0 }
  let r ← Cli.LineReader.new (IO.FS.Stream.ofBuffer buf)
  check ((← r.next) matches .undecodable) "an invalid-UTF-8 line is undecodable, not empty"
  check ((← r.next) matches .line "") "a genuinely empty line still reads as empty"
  check ((← r.next) matches .line "[\"version\"]") "good lines around it still read"
  check ((← r.next) matches .eof) "eof after the last line"
  -- invalid bytes after a valid prefix poison the whole line
  let buf ← IO.mkRef { data := "[\"ver".toUTF8 ++ bad ++ "\n".toUTF8, pos := 0 }
  let r ← Cli.LineReader.new (IO.FS.Stream.ofBuffer buf)
  check ((← r.next) matches .undecodable) "a valid prefix does not rescue bad bytes"

-- #96: `Handle.read n` on a pipe is `fread` and blocks until *n* bytes or
-- EOF, so a peer whose line is shorter than the read chunk wedged `serve`.
-- Byte-wise reads fix it; model the pipe deterministically by clamping
-- every read to one byte and asserting lines still assemble.
def testStdioShortReads : IO Unit := do
  let buf ← lineStream "[\"version\"]\n[\"ping\"]\ntail"
  let slow := IO.FS.Stream.ofBuffer buf
  let s := { slow with read := fun _ => slow.read 1 }
  let r ← Cli.LineReader.new s
  check ((← r.next) matches .line "[\"version\"]") "a line assembles across one-byte reads"
  check ((← r.next) matches .line "[\"ping\"]") "pushback still works with one-byte reads"
  check ((← r.next) matches .line "tail") "an unterminated line still assembles"
  check ((← r.next) matches .eof) "eof still surfaces"
/-- The host spec parser (issue #62, comma-in-path): a raw comma splits
    the launch line, `\,` is a literal comma, in name, exe, and args. -/
def testHostSpecParsing : IO Unit := do
  let ok (s : String) : IO (String × String × List String) :=
    match Host.parseSpec s with
    | .ok r => pure r
    | .error m => throw <| IO.userError s!"FAIL: {String.quote s} should parse: {m}"
  let bad (s : String) : IO Unit :=
    match Host.parseSpec s with
    | .ok _ => throw <| IO.userError s!"FAIL: {String.quote s} should not parse"
    | .error _ => pure ()
  let (n, e, as) ← ok "a=exe"
  check (n == "a" && e == "exe" && as == []) "a plain name=exe spec parses"
  let (n, e, as) ← ok "a=exe,--db,path"
  check (n == "a" && e == "exe" && as == ["--db", "path"]) "exe and args split on raw commas"
  let (n, e, as) ← ok "probe=/opt/my\\,tools/leandb"
  check (n == "probe" && e == "/opt/my,tools/leandb" && as == [])
    "an escaped comma inside the exe path is a literal comma"
  let (_, _, as) ← ok "a=exe,--db,my\\,db.sqlite"
  check (as == ["--db", "my,db.sqlite"]) "an escaped comma inside an arg is a literal comma"
  let (n, _, _) ← ok "my\\,name=exe"
  check (n == "my,name") "an escaped comma inside the name is a literal comma"
  let (n, e, as) ← ok "a=exe=x,--db,y=2"
  check (n == "a" && e == "exe=x" && as == ["--db", "y=2"]) "later =s stay inside the launch line"
  bad "=exe"
  bad "a="
  bad "justname"

/-- The host's `--port` resolves through `Cli.portOf` (issue #56: the
    wrap bug bound port mod 2^16 while the banner echoed the raw Nat). -/
def testHostPortWiring : IO Unit := do
  match Host.parseArgs ["--port", "70000", "a=exe"] with
  | .ok (p, h, _, d, specs) =>
      check (p == some "70000") "the --port flag survives as its string"
      check (d == none) "no --handshake-ms leaves the default deadline"
      check (h == "127.0.0.1" && specs == ["a=exe"]) "the rest of the argv still parses"
      check ((Cli.portOf (p.getD "")).toOption.isNone) "a port beyond 65535 is refused, not wrapped"
  | .error m => check false s!"host argv should parse: {m}"
  match Host.parseArgs ["--port", "0", "a=exe"] with
  | .ok (p, _, _, _, _) =>
      check ((Cli.portOf (p.getD "")).toOption.isNone) "port 0 is refused"
  | .error m => check false s!"host argv should parse: {m}"
  match Host.parseArgs ["--port", "7654", "a=exe"] with
  | .ok (p, _, _, _, _) =>
      check ((Cli.portOf (p.getD "")).toOption == some 7654) "an in-range port resolves as-is"
  | .error m => check false s!"host argv should parse: {m}"
  match Host.parseArgs ["--handshake-ms", "120000", "--port", "7654", "a=exe"] with
  | .ok (_, _, _, d, specs) =>
      check (d == some 120000 && specs == ["a=exe"]) "--handshake-ms sets the spawn deadline"
  | .error m => check false s!"host argv should parse: {m}"
  check (Host.parseArgs ["--handshake-ms", "soon", "a=exe"] matches .error _)
    "a non-numeric --handshake-ms is refused"

/-- The response-line guard (issue #62, uncapped read + desync): only a
    JSON object line is a response; eof, an undecodable line, an over-cap
    line, or a stray non-object line is a transport error, and the
    tooLong refusal names the cap. -/
def testProcessLineGuard : IO Unit := do
  check ((Client.processLine (.line "{\"ok\":true}")).toOption.isSome) "a JSON object line is a response"
  check ((Client.processLine (.line "hello from the base")).toOption.isNone)
    "a stray non-JSON line is a transport error, not a response"
  check ((Client.processLine (.line "[1,2,3]")).toOption.isNone)
    "a stray JSON non-object line is a transport error"
  check ((Client.processLine .eof).toOption.isNone) "eof is a transport error"
  check ((Client.processLine .undecodable).toOption.isNone)
    "an invalid-UTF-8 line is a transport error (#57)"
  match Client.processLine .tooLong with
  | .error m =>
      check ((m.splitOn "cap").length > 1) s!"the tooLong refusal names the cap: {m}"
  | .ok _ => check false "an over-cap line must be refused"

/-- The capped child-stdout reader: `Handle.read n` is `fread` and would
    wedge on a live pipe with a partial line, so the reader reads
    byte-wise; the cap bounds what an uncapped `getLine` would buffer. -/
def testNextLineCap : IO Unit := do
  let p : System.FilePath := ".lake" / "leandb_test_line.txt"
  IO.FS.writeFile p "ping\npong\ntail"
  try
    let h ← IO.FS.Handle.mk p .read
    check ((← Client.nextLine h) matches .line "ping") "first line"
    check ((← Client.nextLine h) matches .line "pong") "next line still reads"
    check ((← Client.nextLine h) matches .line "tail") "unterminated final line"
    check ((← Client.nextLine h) matches .eof) "eof after the last line"
  finally IO.FS.removeFile p
  IO.FS.writeFile p "abcdef\nok\n"
  try
    let h ← IO.FS.Handle.mk p .read
    check ((← Client.nextLine h 3) matches .tooLong) "a line beyond the budget is refused"
  finally IO.FS.removeFile p
  IO.FS.writeFile p "abcd\n"
  try
    let h ← IO.FS.Handle.mk p .read
    check ((← Client.nextLine h 4) matches .line "abcd") "a line at the budget reads"
  finally IO.FS.removeFile p
  -- invalid bytes are `undecodable`, not a silently emptied line (#57)
  let bad : ByteArray := (ByteArray.empty.push 0xFF).push 0xFE
  IO.FS.writeFile p ""
  let w ← IO.FS.Handle.mk p .write
  w.write ("pre".toUTF8 ++ bad ++ "\ntail\n".toUTF8)
  try
    let h ← IO.FS.Handle.mk p .read
    check ((← Client.nextLine h) matches .undecodable) "a line of invalid bytes is undecodable"
    check ((← Client.nextLine h) matches .line "tail") "good lines after it still read"
    check ((← Client.nextLine h) matches .eof) "eof after the last line"
  finally IO.FS.removeFile p
  IO.FS.writeFile p ""
  let w ← IO.FS.Handle.mk p .write
  w.write ("tail".toUTF8 ++ bad ++ "\n".toUTF8)
  try
    let h ← IO.FS.Handle.mk p .read
    check ((← Client.nextLine h) matches .undecodable) "bad bytes after a valid prefix poison the line"
  finally IO.FS.removeFile p
