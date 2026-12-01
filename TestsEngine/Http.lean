import TestsEngine.Footprints
import Std.Http.Test.Helpers

/-! HTTP body limits and the HTTP dispatch gate (#79). -/

open LeanDb

def testHttpBodyLimits : IO Unit := do
  check ((Http.bodyLimitOf none).toOption == some (2 * 1024 * 1024)) "HTTP default body limit"
  check ((Http.bodyLimitOf (some "4096")).toOption == some 4096) "HTTP body limit override"
  for s in ["", "0", "-1", "1.5", "oops"] do
    check ((Http.bodyLimitOf (some s)).toOption.isNone) s!"invalid HTTP limit {s}"
  let calls ← IO.mkRef (0 : Nat)
  let resolve : Http.Resolver := fun segs => return .ok (segs, "test", fun _ => do
    calls.modify (· + 1)
    return Lean.Json.mkObj [("ok", .bool true)])
  let handler := Http.handleRequestWithLimit 8 (.bearer "test-token") resolve
  let config := Http.serverConfig 8
  let reqPrefix := "POST /rpc HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nConnection: close\r\n"
  let auth := "Authorization: Bearer test-token\r\n"
  let run := fun (name raw status : String) (cfg : Std.Http.Config) => do
    Std.Http.Internal.Test.checkClose name raw handler
      (fun bytes => Std.Http.Internal.Test.assertStatus bytes s!"HTTP/1.1 {status}") cfg
  -- A valid JSON body exactly at the boundary still dispatches.
  run "body at limit" (reqPrefix ++ auth ++ "Content-Length: 8\r\n\r\n[\"help\"]") "200" config
  check ((← calls.get) == 1) "accepted body dispatched once"
  -- Reject from the headers, without waiting for or allocating the body.
  run "oversized content length" (reqPrefix ++ auth ++ "Content-Length: 9\r\n\r\n") "413" config
  -- Each chunk fits, but the sum does not.
  run "cumulative chunk limit" (reqPrefix ++ auth ++ "Transfer-Encoding: chunked\r\n\r\n5\r\n[\"hel\r\n4\r\np\"] \r\n0\r\n\r\n") "413" config
  run "valid prefix of rejected body" (reqPrefix ++ auth ++ "Transfer-Encoding: chunked\r\n\r\n8\r\n[\"help\"]\r\n1\r\n \r\n0\r\n\r\n") "413" config
  run "oversized chunk header" (reqPrefix ++ auth ++ "Transfer-Encoding: chunked\r\n\r\n800001\r\n") "413" config
  -- Direct handler users can supply a looser parser configuration. The
  -- handler still refuses before parsing or dispatching the oversized body.
  run "handler body budget" (reqPrefix ++ auth ++ "Content-Length: 9\r\n\r\n[\"help\"] ") "413" (Http.serverConfig 32)
  run "auth before JSON parsing" (reqPrefix ++ "Content-Length: 8\r\n\r\nnot-json") "401" config
  check ((← calls.get) == 1) "rejected requests never dispatched"
  -- Host / Origin / Content-Type (#40)
  check (Http.isLoopbackHost "127.0.0.1" && Http.isLoopbackHost "localhost")
    "loopback names"
  check (!Http.isLoopbackHost "0.0.0.0" && !Http.isLoopbackHost "evil.example")
    "non-loopback names"
  check (Http.hostAllowed "127.0.0.1" "localhost:7411") "Host localhost is loopback"
  check (!Http.hostAllowed "127.0.0.1" "evil.example") "a foreign Host is refused"
  check (Http.originAllowed "127.0.0.1" none) "missing Origin is allowed"
  check (Http.originAllowed "127.0.0.1" (some "http://127.0.0.1:9")) "loopback Origin"
  check (!Http.originAllowed "127.0.0.1" (some "http://evil.example")) "foreign Origin"
  check (Http.isJsonContentType "application/json") "plain JSON type"
  check (Http.isJsonContentType "application/json; charset=utf-8") "JSON with charset"
  check (!Http.isJsonContentType "text/plain") "text/plain is not JSON"
  let openHandler := Http.handleRequestWithLimit 64 .open resolve
  let openCfg := Http.serverConfig 64
  let runOpen := fun (name raw status : String) => do
    Std.Http.Internal.Test.checkClose name raw openHandler
      (fun bytes => Std.Http.Internal.Test.assertStatus bytes s!"HTTP/1.1 {status}") openCfg
  runOpen "foreign host" "POST /rpc HTTP/1.1\r\nHost: evil.example\r\nContent-Type: application/json\r\nContent-Length: 8\r\nConnection: close\r\n\r\n[\"help\"]" "403"
  runOpen "foreign origin" "POST /rpc HTTP/1.1\r\nHost: localhost\r\nOrigin: http://evil.example\r\nContent-Type: application/json\r\nContent-Length: 8\r\nConnection: close\r\n\r\n[\"help\"]" "403"
  runOpen "missing content-type" "POST /rpc HTTP/1.1\r\nHost: localhost\r\nContent-Length: 8\r\nConnection: close\r\n\r\n[\"help\"]" "415"
  check ((← calls.get) == 1) "Host/Origin/Content-Type refusals never dispatch"


/-! ## HTTP dispatch gate (#79): long verbs hold the engine, fast verbs
    answer 503 behind them instead of pinning a worker, and queue behind
    ordinary verbs however long they take -/

private partial def holdUntil (release : IO.Ref Bool) : Std.Async.ContextAsync Unit := do
  unless ← release.get do
    Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 2)
    holdUntil release

/-- Poll the event log until `needle` shows up (bounded, so a broken
    gate fails the test instead of hanging it). -/
private partial def awaitLog (events : IO.Ref (Array String)) (needle : String)
    (tries : Nat := 2500) : Std.Async.ContextAsync Unit := do
  if (← events.get).contains needle then
    return ()
  if tries == 0 then
    throw (IO.userError s!"gate test never observed {needle}; events: {(← events.get)}")
  Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 2)
  awaitLog events needle (tries - 1)

/-- Poll until `n` requests wait in the gate's line (bounded, like
    `awaitLog`), so a test knows a request is queued before it acts. -/
private partial def awaitWaiting (gate : Http.Gate) (n : Nat) (tries : Nat := 2500) :
    Std.Async.ContextAsync Unit := do
  if (← gate.waiting) == n then
    return ()
  if tries == 0 then
    throw (IO.userError s!"gate test never saw {n} waiting; saw {← gate.waiting}")
  Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 2)
  awaitWaiting gate n (tries - 1)

/-- Event position, `size` when absent (so order checks fail loudly). -/
private def posOf (ev : Array String) (needle : String) : Nat :=
  ev.idxOf? needle |>.getD ev.size

open Std.Async in
def testHttpGate : IO Unit := do
  -- One fake dispatcher behind the real gate: `backup` (long) and
  -- `rows slow` (ordinary) hold the engine until the test releases them,
  -- so ordering never depends on wall clocks.
  let events ← IO.mkRef (#[] : Array String)
  let log : String → IO Unit := fun s => events.modify (·.push s)
  let release ← IO.mkRef false
  let releaseSlow ← IO.mkRef false
  let gate ← Http.Gate.new (fastTimeoutMs := 30)
  let dispatch : List String → ContextAsync Lean.Json :=
    gate.dispatch <| fun argv => do
      if argv == ["backup"] then
        log "backup start"
        holdUntil release
        log "backup end"
      else if argv == ["restore", "f"] then
        log "restore start"
        log "restore end"
      else if argv == ["rows", "slow"] then
        log "slow start"
        holdUntil releaseSlow
        log "slow end"
      else if let ["rows", t] := argv then
        log s!"rows {t} ran"
      return Lean.Json.mkObj [("ok", .bool true)]
  let resolve : Http.Resolver := fun segs => return .ok (segs, "test", dispatch)
  let handler := Http.handleRequestWithLimit 64 .open resolve
  let cfg := Http.serverConfig 64
  -- one mock connection, one raw request, the response bytes back
  let run (name raw : String) : ContextAsync ByteArray := do
    let (client, server) ← Std.Http.Internal.Mock.new
    client.send raw.toUTF8
    Std.Http.Server.serveConnection server handler cfg
    let res ← client.recv?
    log name
    return res.getD .empty
  -- a request in the background that logs `<name>: 200` once served
  let spawn (name raw : String) : ContextAsync Unit :=
    ContextAsync.background do
      let text := String.fromUTF8! (← run s!"{name} got" raw)
      log (if text.startsWith "HTTP/1.1 200" then s!"{name}: 200" else s!"{name}: {text}")
  let backupRaw :=
    "POST /backup HTTP/1.1\r\nHost: localhost\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
  let restoreRaw :=
    "POST /restore HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\n" ++
    "Content-Length: 12\r\nConnection: close\r\n\r\n{\"file\":\"f\"}"
  let healthzRaw := "GET /healthz HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n"
  let fastRaw := "GET /tables/t HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n"
  let getRaw (path : String) :=
    s!"GET {path} HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n"
  let orchestrate : ContextAsync Unit := do
    -- 1. the long verb takes the engine and holds it past any deadline
    ContextAsync.background (run "backup got" backupRaw)
    awaitLog events "backup start"
    -- 2. /healthz answers while the engine is held
    let hz ← run "healthz got" healthzRaw
    check ((String.fromUTF8! hz).startsWith "HTTP/1.1 200")
      s!"/healthz answers during the long op: {String.fromUTF8! hz}"
    -- 3. a fast verb times out at the gate: 503 + Retry-After, promptly
    let fast ← run "fast 503 got" fastRaw
    let fastText := String.fromUTF8! fast
    check (fastText.startsWith "HTTP/1.1 503") s!"a fast verb under load gets 503: {fastText}"
    check (fastText.toLower.contains "retry-after") s!"the 503 carries Retry-After: {fastText}"
    check (fastText.contains "long operation (backup)")
      s!"the 503 names the long verb it waited behind: {fastText}"
    -- 4. a second long verb queues behind the first and never interleaves
    ContextAsync.background (run "restore got" restoreRaw)
    awaitWaiting gate 1
    check (!((← events.get).contains "restore start"))
      "a queued long verb does not start while the engine is held"
    release.set true
    awaitLog events "restore end"
    let ev ← events.get
    check (posOf ev "backup end" < posOf ev "restore start") s!"long verbs serialize: {ev}"
    check (posOf ev "healthz got" < posOf ev "backup end") s!"/healthz ran during the long op: {ev}"
    check (posOf ev "fast 503 got" < posOf ev "backup end") s!"the fast verb gave up during the long op: {ev}"
    -- 5. a fast verb is served again once the long verb is done
    let fast2 ← run "fast ok got" fastRaw
    check ((String.fromUTF8! fast2).startsWith "HTTP/1.1 200")
      s!"a fast verb is served after the long verb: {String.fromUTF8! fast2}"
    -- both long verbs drained: the long one itself never saw a 503
    awaitLog events "backup got"
    awaitLog events "restore got"
    let ev ← events.get
    check (posOf ev "backup start" < posOf ev "backup got") s!"the long verb completed: {ev}"
    -- 6. behind a slow *ordinary* verb nothing times out: fast verbs wait
    --    well past `fastTimeoutMs`, then are served in arrival order
    ContextAsync.background (run "slow got" (getRaw "/tables/slow"))
    awaitLog events "slow start"
    spawn "a" (getRaw "/tables/a")
    awaitWaiting gate 1
    spawn "b" (getRaw "/tables/b")
    awaitWaiting gate 2
    -- several timeouts' worth: a gate that bounded every wait gives up here
    Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 100)
    let ev ← events.get
    check (!ev.contains "a got" && !ev.contains "b got" && (← gate.waiting) == 2)
      s!"fast verbs keep waiting behind a slow ordinary verb: {ev}"
    releaseSlow.set true
    awaitLog events "a: 200"
    awaitLog events "b: 200"
    awaitLog events "slow got"
    let ev ← events.get
    check (posOf ev "slow end" < posOf ev "rows a ran" && posOf ev "rows a ran" < posOf ev "rows b ran")
      s!"waiters are served after the holder, oldest first: {ev}"
  Async.block orchestrate.run
