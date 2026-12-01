import TestsEngine.StdioHost

/-! Scaffold reserved modules and TOML emission (#69, #70), MCP over the handler
(#63, #64), and the host handshake deadline. -/

open LeanDb

/-! ## Scaffold: reserved modules and TOML emission (issues #69, #70) -/

def testScaffoldReservedModule : IO Unit := do
  check (Scaffold.moduleOf "main" == "Main") "main mangles to Main"
  -- `leandb new main` used to mangle to module `Main`, collapsing the
  -- lib-root aggregate and the CLI entrypoint onto one `Main.lean` and
  -- emitting a self-importing package (#69).
  for s in ["main", "option", "json", "int", "lean_db", "stored", "sql_type"] do
    check (!Scaffold.validName s) s!"a name mangling to a reserved module is refused: {s}"
  for s in ["price_watch", "note_store", "a1", "x"] do
    check (Scaffold.validName s) s!"an ordinary snake_case name stays valid: {s}"

def testTomlString : IO Unit := do
  check (Scaffold.tomlString "plain" == "\"plain\"") "a plain string is just quoted"
  check (Scaffold.tomlString "" == "\"\"") "the empty string is still quoted"
  check (Scaffold.tomlString "a\"b" == "\"a\\\"b\"") "a double quote is escaped"
  check (Scaffold.tomlString "a\\b" == "\"a\\\\b\"") "a backslash is escaped"
  check (Scaffold.tomlString "a\tb\nc\rd" == "\"a\\tb\\nc\\rd\"") "the short escapes"
  check (Scaffold.tomlString "a\x01b" == "\"a\\u0001b\"") "control characters use \\uXXXX"
  check (Scaffold.tomlString "a\x0bb" == "\"a\\u000bb\"") "vertical tab has no short escape"
  check (Scaffold.tomlString "\x7f" == "\"\\u007f\"") "DEL is escaped, never raw"
  let nasty := "http://x\x01y\"z\\q\n\t\x0b\x7fé"
  let rendered := Scaffold.tomlString nasty
  check (!(rendered.toList.any fun c => c.toNat < 0x20 || c.toNat == 0x7f))
    "no raw control bytes survive"
  check ((rendered.splitOn "\\x").length == 1) "no Lean-style \\x escapes survive"
  check ((rendered.splitOn "\\u").length == 4) "every escaped control char is \\uXXXX"
  check (Import.tomlString nasty == rendered) "the importer's escaper agrees with the scaffold's"

/-- MCP over the handler: notifications never answered, bad arguments
    refused (issues #63, #64). -/

private def mcpDbPath : System.FilePath := ".lake" / "leandb_test_mcp.sqlite"

def testMcpRpc : IO Unit := do
  if ← mcpDbPath.pathExists then IO.FS.removeFile mcpDbPath
  discard <| expectOk (← withDb mcpDbPath [Entity.spec Probe] (pure ())) "create the mcp probe"
  let b : Base := { name := "m", tables := [CliTable.of Probe] }
  let inst := Instance.ofPath mcpDbPath
  let sess ← expectOk (← Cli.Session.open b inst) "open the mcp session"
  let parse (s : String) : Lean.Json :=
    match Lean.Json.parse s with
    | .ok j => j
    | .error e => panic! s!"bad test JSON: {e}"
  let answer (line : String) : IO (Option String) := do
    match ← Mcp.respond b inst sess (parse line) with
    | none => pure none
    | some r => pure r.compress
  let codeOf (r : Option String) : Option Int :=
    match r with
    | none => none
    | some t =>
      match (parse t).getObjVal? "error" with
      | .ok e => (e.getObjValAs? Int "code").toOption
      | .error _ => none
  let countOf (r : Option String) : Option Nat :=
    match r with
    | none => none
    | some t =>
      match (parse t).getObjVal? "result" with
      | .ok res => match res.getObjVal? "structuredContent" with
        | .ok sc => (sc.getObjValAs? Nat "count").toOption
        | .error _ => none
      | .error _ => none
  -- a request still gets its reply, echoing the id
  let hi ← answer "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{}}"
  check (((parse (hi.getD "")).getObjValAs? Int "id").toOption == some 1) "a request's reply echoes its id"
  -- #64: a notification with a known method gets no reply
  let r ← answer "{\"jsonrpc\":\"2.0\",\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2025-06-18\"}}"
  check (r == none) "a known-method notification gets no reply"
  let r ← answer "{\"jsonrpc\":\"2.0\",\"method\":\"tools/list\"}"
  check (r == none) "tools/list as a notification gets no reply"
  let r ← answer "{\"jsonrpc\":\"2.0\",\"method\":\"frobnicate\"}"
  check (r == none) "an unknown-method notification still gets no reply"
  -- #64: tools/call as a notification gets no reply and is never executed
  let r ← answer "{\"jsonrpc\":\"2.0\",\"method\":\"tools/call\",\"params\":{\"name\":\"insert_probe\",\"arguments\":{\"row\":{\"label\":\"ghost\"}}}}"
  check (r == none) "tools/call as a notification gets no reply"
  let rows ← b.handle inst sess ["rows", "probe"]
  check ((rows.getObjValAs? Nat "count").toOption == some 0) "the notification never executed the tool"
  -- #64: id:null is an invalid request (-32600), not a notification, and
  -- the tool it names is not executed
  let r ← answer "{\"jsonrpc\":\"2.0\",\"id\":null,\"method\":\"tools/call\",\"params\":{\"name\":\"insert_probe\",\"arguments\":{\"row\":{\"label\":\"ghost\"}}}}"
  check (codeOf r == some (-32600)) s!"an id:null request is invalid, got {r}"
  let rows ← b.handle inst sess ["rows", "probe"]
  check ((rows.getObjValAs? Nat "count").toOption == some 0) "the id:null request never executed the tool"
  -- #63: a malformed eq is refused with -32602, unfiltered rows never returned
  let r ← answer "{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"tools/call\",\"params\":{\"name\":\"rows_probe\",\"arguments\":{\"eq\":\"label=ghost\"}}}"
  check (codeOf r == some (-32602)) s!"a string eq is refused with -32602, got {r}"
  check ((r.getD "").contains "eq") "the refusal names the argument"
  check (((parse (r.getD "")).getObjVal? "result").toOption.isNone) "no result accompanies the refusal"
  -- #63: an array eq with a non-string member is refused too
  let r ← answer "{\"jsonrpc\":\"2.0\",\"id\":9,\"method\":\"tools/call\",\"params\":{\"name\":\"rows_probe\",\"arguments\":{\"eq\":[5]}}}"
  check (codeOf r == some (-32602)) s!"a non-string eq member is refused with -32602, got {r}"
  -- #63: a non-scalar limit is refused
  let r ← answer "{\"jsonrpc\":\"2.0\",\"id\":8,\"method\":\"tools/call\",\"params\":{\"name\":\"rows_probe\",\"arguments\":{\"limit\":{\"n\":5}}}}"
  check (codeOf r == some (-32602)) s!"an object limit is refused with -32602, got {r}"
  -- the well-formed path is unchanged: absent eq is no filter, a real eq filters
  discard <| b.handle inst sess ["insert", "probe", "{\"label\":\"keep\"}"]
  let rowsNone ← answer "{\"jsonrpc\":\"2.0\",\"id\":10,\"method\":\"tools/call\",\"params\":{\"name\":\"rows_probe\",\"arguments\":{}}}"
  check (countOf rowsNone == some 1) "an absent eq still means no filter"
  let rowsFiltered ← answer "{\"jsonrpc\":\"2.0\",\"id\":11,\"method\":\"tools/call\",\"params\":{\"name\":\"rows_probe\",\"arguments\":{\"eq\":[\"label=ghost\"]}}}"
  check (countOf rowsFiltered == some 0) "an array eq filters as before"
  let rowsKeep ← answer "{\"jsonrpc\":\"2.0\",\"id\":12,\"method\":\"tools/call\",\"params\":{\"name\":\"rows_probe\",\"arguments\":{\"eq\":[\"label=keep\"]}}}"
  check (countOf rowsKeep == some 1) "the eq filter matches the inserted row"
  -- argvOf: the same contract, on the argv level
  let noEq := Mcp.argvOf b "rows_probe" (parse "{\"limit\":5}")
  check (noEq.toOption == some ["rows", "probe", "--limit", "5"]) "absent eq is no filter"
  match Mcp.argvOf b "rows_probe" (parse "{\"eq\":\"label=keep\"}") with
  | .error m => check (m.contains "eq") s!"the argvOf refusal names eq, got {m}"
  | .ok _ => pure ()
  match Mcp.argvOf b "rows_probe" (parse "{\"eq\":[\"label=keep\"]}") with
  | .error _ => pure ()
  | .ok argv => check (argv == ["rows", "probe", "--eq", "label=keep"]) "a real eq becomes --eq pairs"
  -- a non-object message is an invalid request, not a notification
  let r ← answer "3"
  check (codeOf r == some (-32600)) s!"a non-object message is invalid, got {r}"

/-- #62 facet 2: `Host.spawn` gives up on a child that never answers the
    `version` handshake — silent, or stalled mid-banner-line — within the
    deadline, kills it, and names the failed spec. The tests inject a
    small deadline; production defaults to `handshakeDeadlineMs` (30 s). -/
def testHostHandshakeDeadline : IO Unit := do
  -- a silent child: sh -c 'sleep 30' (spawn appends `serve` as argv0)
  let t0 ← IO.monoMsNow
  let sleepy ← Host.spawn "sleepy=sh,-c,sleep 30" 400
  let elapsed := (← IO.monoMsNow) - t0
  match sleepy with
  | .error m =>
      check (elapsed < 3000) s!"the deadline fired, not forever: {elapsed} ms"
      check ((m.splitOn "sleepy").length > 1 && (m.splitOn "sh,").length > 1)
        s!"the diagnostic names name and exe, got {m}"
      check ((m.splitOn "handshake").length > 1) s!"the diagnostic names the handshake, got {m}"
  | .ok _ => throw <| IO.userError "FAIL: a silent child must be refused"
  -- a child that emits a partial line then sleeps: same deadline treatment
  let t0 ← IO.monoMsNow
  let stally ← Host.spawn "stally=sh,-c,printf part; sleep 30" 400
  let elapsed := (← IO.monoMsNow) - t0
  match stally with
  | .error m =>
      check (elapsed < 3000) s!"the mid-line stall must hit the deadline: {elapsed} ms"
      check ((m.splitOn "stally").length > 1) s!"the diagnostic names the spec, got {m}"
  | .ok _ => throw <| IO.userError "FAIL: a mid-line stalled child must be refused"
  -- a healthy child still registers, with the fingerprint it reported
  match ← Host.spawn "healthy=sh,-c,read l; echo '{\"code_fingerprint\":\"\"}'" 1000 with
  | .error m => throw <| IO.userError s!"FAIL: a responding child must register: {m}"
  | .ok c =>
      check (c.name == "healthy") "the child keeps its spec name"
      check (c.fingerprint == "") "the fingerprint comes from the handshake"
      c.client.close
