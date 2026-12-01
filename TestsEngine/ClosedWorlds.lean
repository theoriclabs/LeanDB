import TestsEngine.Pure

/-! Closed worlds: closed-enum columns, defaults, REAL literals, INTEGER
default rendering. -/

open LeanDb

/-! ## Closed worlds -/

inductive Status where
  | backlog | inProgress | done
  deriving Repr, DecidableEq, Ord, LeanDb.ClosedEnum

structure Todo where
  title : String
  status : Status
  deriving Repr, LeanDb.Entity

private def Status.rank : Status → Nat
  | .backlog => 0 | .inProgress => 1 | .done => 2

private instance : LT Status := ⟨fun a b => a.rank < b.rank⟩
private instance (a b : Status) : Decidable (a < b) := by
  change Decidable (a.rank < b.rank)
  infer_instance

private instance (a b : Option Nat) : Decidable (a < b) := by
  change Decidable (Option.lt (fun x y : Nat => x < y) a b)
  cases a <;> cases b <;> simp [Option.lt] <;> infer_instance

structure MaybeRank where
  score : Option Nat
  deriving Repr, LeanDb.Entity

-- Closed types are not entities: there is nothing to insert into or
-- delete from — this must not typecheck.
#check_failure insert Status Status.backlog

/-- Regression: structure field defaults must compile in the derived
    instance and be honored when JSON omits the field. -/
structure Draft where
  title : String
  status : Status := .backlog
  score : Nat := 10
  note : Option Nat := some 5
  deriving Repr, LeanDb.Entity

def testDefaults : IO Unit := do
  let cols := Entity.columns Draft
  check (cols.map (·.dflt) == #[none, some (.text "backlog"), some (.int 10), some (.int 5)])
    s!"defaults reified into the column specs, got {repr (cols.map (·.dflt))}"
  let ddl := (Entity.spec Draft).ddl
  check (((ddl.splitOn "DEFAULT 'backlog'").length == 2) && ((ddl.splitOn "DEFAULT 10").length == 2))
    s!"DDL carries DEFAULT clauses, got {ddl}"
  check (ddl ==
      "CREATE TABLE IF NOT EXISTS \"draft\" (id INTEGER PRIMARY KEY AUTOINCREMENT, \"title\" TEXT NOT NULL, \"status\" TEXT NOT NULL DEFAULT 'backlog' CHECK (\"status\" IN ('backlog', 'inProgress', 'done')), \"score\" INTEGER NOT NULL DEFAULT 10, \"note\" INTEGER DEFAULT 5)")
    s!"draft DDL golden (defaults reified through fieldSpec), got {ddl}"
  let d1 := (Lean.Json.parse "{\"title\":\"t\"}").toOption.bind
    fun j => (rowOfJson Draft j).toOption
  check (d1.map (fun d => d.status == .backlog && d.score == 10 && d.note == some 5) == some true)
    "omitted fields take defaults"
  let d2 := (Lean.Json.parse "{\"title\":\"t\",\"note\":null}").toOption.bind
    fun j => (rowOfJson Draft j).toOption
  check (d2.map (·.note == none) == some true) "explicit null beats a default"

/-- Parse a rendered REAL literal back through SQLite itself — the actual
    consumer of a DDL DEFAULT. (`String.toFloat?` does not exist on this
    toolchain, and SQLite's parser is the one that matters here.) -/
private def sqliteReal (lit : String) : IO (Option Float) := do
  let db ← SQLite.open ":memory:"
  let stmt ← db.prepare s!"SELECT ({lit})"
  if ← stmt.step then return some (← stmt.columnDouble 0) else return none

def testRealLiterals : IO Unit := do
  -- Float.toString prints six decimals (printf %f): every value here was
  -- silently misrecorded in DDL defaults and frozen snapshots (issue #34)
  let vals : List Float := [0.1, 1/3, 1e-300, 5e-7, 1e300, -0.0, 123456.789012345, 0.000001]
  for v in vals do
    match renderRealExact v with
    | .error m => throw <| IO.userError s!"FAIL: {v} must render exactly, got error: {m}"
    | .ok lit =>
        match ← sqliteReal lit with
        | some back => check (back == v) s!"exact REAL literal {lit} must round-trip to {v}, got {back}"
        | none => throw <| IO.userError s!"FAIL: no row for literal {lit}"
  -- a tiny REAL default must survive the DDL, not collapse to 0.000000
  let tiny : TableSpec :=
    ⟨"tiny", #[{ name := "ratio", sqlType := .real, nullable := false, fkTable := none,
                 dflt := some (.real 1e-300) }], #[], none⟩
  let ddl := tiny.ddl
  let some lit := (renderRealExact 1e-300).toOption
    | throw <| IO.userError "FAIL: 1e-300 must render exactly"
  -- the default token in the DDL is the exact literal, not a six-decimal
  -- rounding of it (`DEFAULT 0.000000` is what Float.toString used to emit)
  let defaultTok := ((((ddl.splitOn "DEFAULT ").getD 1 "").splitOn ",").getD 0 "").splitOn ")" |>.getD 0 ""
  check (defaultTok == lit) s!"DDL default must be the exact literal, got {defaultTok}"
  -- the DDL is executable and the stored default is the exact value
  let db ← SQLite.open ":memory:"
  db.exec ddl
  db.exec "INSERT INTO tiny DEFAULT VALUES"
  let stmt ← db.prepare "SELECT ratio FROM tiny"
  if ← stmt.step then
    check ((← stmt.columnDouble 0) == 1e-300) "the stored REAL default is the exact value"
  else throw <| IO.userError "FAIL: default insert produced no row"
  -- a frozen snapshot carries the exact literal too (Render.colLit)
  let snap := Render.specsLit [tiny]
  check ((snap.splitOn s!"LeanDb.Col.real ({lit})").length == 2)
    s!"frozen snapshot must carry the exact literal, got {snap}"
  check (Render.colLit (.real 5e-7) != "LeanDb.Col.real (0.000000)")
    "a sub-microscopic REAL must not render as the six-decimal rounding 0.000000"
  -- non-finite REAL defaults are refused loudly, not rendered as inf/NaN
  let bad (v : Float) : TableSpec :=
    ⟨"bad", #[{ name := "ratio", sqlType := .real, nullable := false, fkTable := none,
                dflt := some (.real v) }], #[], none⟩
  match validateSchema [bad (1.0/0.0)] with
  | .error (.schemaInvalid msg) =>
      check ((msg.splitOn "bad.ratio").length == 2) s!"refusal must name table and column, got {msg}"
  | _ => throw <| IO.userError "FAIL: an infinite REAL default must be refused"
  match validateSchema [bad (0.0/0.0)] with
  | .error _ => pure ()
  | .ok _ => throw <| IO.userError "FAIL: a NaN REAL default must be refused"

def testIntDefaultRender : IO Unit := do
  -- `f -5` parses as binary subtraction in Lean, not application to a
  -- negative literal, and even parenthesized the magnitude of
  -- `Int64.minValue` is outside Int64 literal range: a frozen snapshot
  -- renders ints via `Int64.ofNat` (negated when negative), mirroring
  -- the derive's own emitter, so the text re-elaborates to the same
  -- value (`migrate freeze` must produce compilable Lean, issue #61)
  check (Render.colLit (.int (-5)) == "LeanDb.Col.int (-(Int64.ofNat 5))")
    s!"a negative Int64 default renders as a negated ofNat, got {Render.colLit (.int (-5))}"
  check (Render.colLit (.int 7) == "LeanDb.Col.int (Int64.ofNat 7)")
    s!"a non-negative default renders via ofNat, got {Render.colLit (.int 7)}"
  check (Render.colLit (.int Int64.minValue) == "LeanDb.Col.int (-(Int64.ofNat 9223372036854775808))")
    s!"Int64.minValue renders compilably, got {Render.colLit (.int Int64.minValue)}"
  check (Render.colLit (.int Int64.maxValue) == "LeanDb.Col.int (Int64.ofNat 9223372036854775807)")
    s!"Int64.maxValue renders via ofNat, got {Render.colLit (.int Int64.maxValue)}"
  -- a schema with a negative Int64 default freezes to a snapshot that
  -- carries the compilable literal
  let neg : TableSpec :=
    ⟨"negint", #[{ name := "offset", sqlType := .integer, nullable := false, fkTable := none,
                   dflt := some (.int (-5)) }], #[], none⟩
  let snap := Render.specsLit [neg]
  check ((snap.splitOn "LeanDb.Col.int (-(Int64.ofNat 5))").length == 2)
    s!"frozen snapshot must carry the compilable negative literal, got {snap}"


def testClosedEnum : IO Unit := do
  check (roundtrip Status.inProgress && roundtrip Status.done) "closed enum roundtrip"
  check ((fromCol (α := Status) (.text "cancelled")).isOk == false)
    "unknown variant must fail decode"
  check (ClosedEnum.variants Status == #["backlog", "inProgress", "done"]) "variant names"
  check (ClosedEnum.all (α := Status) == #[.backlog, .inProgress, .done]) "all enumerates the world"
  check ((ClosedEnum.all (α := Status)).all fun s => ClosedEnum.decodeName (ClosedEnum.encodeName s) == some s)
    "encode/decode total over the world"
  let cols := Entity.columns Todo
  check ((cols.getD 1 default).enum == some #["backlog", "inProgress", "done"])
    "status column carries its closed world"
  check (((Entity.spec Todo).ddl.splitOn "CHECK").length == 2) "DDL contains CHECK"
  check ((Entity.spec Todo).ddl ==
      "CREATE TABLE IF NOT EXISTS \"todo\" (id INTEGER PRIMARY KEY AUTOINCREMENT, \"title\" TEXT NOT NULL, \"status\" TEXT NOT NULL CHECK (\"status\" IN ('backlog', 'inProgress', 'done')))")
    s!"todo DDL golden, got {(Entity.spec Todo).ddl}"
