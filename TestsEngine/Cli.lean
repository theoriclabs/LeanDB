import TestsEngine.Http

/-! CLI parsing bounds, the seed guard (#87), row-limit pushdown, and freeze
module/name checks. -/

open LeanDb

def testCliLimits : IO Unit := do
  check ((Cli.limitOf "50").toOption == some 50) "ordinary limit parses"
  check ((Cli.limitOf "9223372036854775807").toOption == some 9223372036854775807)
    "the largest Int64 limit is accepted as-is"
  for s in ["9223372036854775808", "18446744073709551615"] do
    check ((Cli.limitOf s).toOption.isNone) s!"a limit beyond Int64 range is refused: {s}"
  check ((Cli.limitOf "oops").toOption.isNone) "a non-numeric limit is refused"

def testPortOf : IO Unit := do
  check ((Cli.portOf "7411").toOption == some 7411) "ordinary port parses"
  check ((Cli.portOf "1").toOption == some 1) "lowest port parses"
  check ((Cli.portOf "65535").toOption == some 65535) "highest port parses"
  for s in ["0", "65536", "70000", "-1", "oops", ""] do
    check ((Cli.portOf s).toOption.isNone) s!"port outside 1..65535 is refused: {s}"

/-! ## Seed guard: the seed verb refuses a non-empty catalog unless --force
    (#87), and the seed runs inside one transaction so a partial seed
    rolls back. -/

private def seedDbPath : System.FilePath := ".lake" / "leandb_test_seed.sqlite"

def testSeedGuard : IO Unit := do
  if ← seedDbPath.pathExists then IO.FS.removeFile seedDbPath
  let seedRow : DbM Unit := do
    let ada ← insert Author ⟨"Ada", 36⟩
    discard <| insert Book ⟨"On Computable Numbers", ada.ref, none⟩
  let b : Base :=
    { name := "seed", tables := [CliTable.of Author, CliTable.of Book], seed := some seedRow }
  let inst := Instance.ofPath seedDbPath
  let sess ← expectOk (← Cli.Session.open b inst) "open the seed probe"
  let code := fun (j : Lean.Json) => (j.getObjValAs? String "code").toOption.getD ""
  let rowsOf := fun (sess : Cli.Session) (t : String) => do
    let j ← b.handle inst sess ["rows", t]
    check ((j.getObjValAs? Bool "ok").toOption == some true) s!"rows {t}: {j}"
    return (j.getObjValAs? Nat "count").toOption.getD 0
  -- the first seed on a fresh instance is admitted
  let first ← b.handle inst sess ["seed"]
  check ((first.getObjValAs? Bool "ok").toOption == some true) s!"fresh seed: {first}"
  check ((← rowsOf sess "author") == 1 && (← rowsOf sess "book") == 1) "seed inserted its rows"
  -- a second seed is refused and the catalog is unchanged
  let refused ← b.handle inst sess ["seed"]
  check (code refused == "migrate") s!"second seed refused: {refused}"
  check (((refused.getObjValAs? String "message").toOption.getD "").contains "--force")
    "the refusal says how to proceed"
  check (Cli.exitCodeOf refused == 2) "the refusal is a typed error, exit 2"
  check ((← rowsOf sess "author") == 1 && (← rowsOf sess "book") == 1)
    "counts unchanged after the refusal"
  -- the `query seed` spelling refuses the same way
  check (code (← b.handle inst sess ["query", "seed"]) == "migrate") "query seed refuses too"
  -- --force is admitted, and admitted again
  let forced ← b.handle inst sess ["seed", "--force"]
  check ((forced.getObjValAs? Bool "ok").toOption == some true) s!"seed --force: {forced}"
  check ((← rowsOf sess "author") == 2 && (← rowsOf sess "book") == 2) "force inserted a second round"
  discard <| b.handle inst sess ["query", "seed", "--force"]
  check ((← rowsOf sess "author") == 3 && (← rowsOf sess "book") == 3) "force again admitted"
  -- an unrecognized argument is still a usage error
  check (Cli.exitCodeOf (← b.handle inst sess ["seed", "oops"]) == 3) "garbage seed argv is usage"
  -- a seed that fails mid-way leaves nothing behind: it runs in one transaction
  let partialPath : System.FilePath := ".lake" / "leandb_test_seed_partial.sqlite"
  if ← partialPath.pathExists then IO.FS.removeFile partialPath
  let failing : Base := { b with
    seed := some (do
      discard <| insert Author ⟨"Grace", 85⟩
      throw (.sqlite "seed boom")) }
  let inst2 := Instance.ofPath partialPath
  let sess2 ← expectOk (← Cli.Session.open failing inst2) "open the partial-seed probe"
  let r ← failing.handle inst2 sess2 ["seed"]
  check (code r == "sqlite") s!"the failing seed reports its error: {r}"
  check ((← rowsOf sess2 "author") == 0) "a partial seed rolls back"

private def rowsDbPath : System.FilePath := ".lake" / "leandb_test_rows_limit.sqlite"

def testRowsLimitPushdown : IO Unit := do
  -- the cap must reach SQL, not trim after a full-table fetch
  if ← rowsDbPath.pathExists then IO.FS.removeFile rowsDbPath
  discard <| expectOk (← withDb rowsDbPath schema do
    for i in [0:10] do
      discard <| insert Author ⟨s!"a{i}", i⟩) "seed ten authors"
  -- the CLI `rows` path (`rowsWhere`): the cap ships as a bound LIMIT ?
  -- over the trivial plan, so exactly three rows are fetched, not ten
  let j ← expectOk (← withDb rowsDbPath schema do
    (CliTable.of Author).rowsWhere [] 3) "rows with limit 3"
  check ((j.getObjValAs? Nat "count").toOption == some 3) s!"three rows: {j}"
  -- direct: fetchFiltered with a cap bounds the fetch itself
  let capped ← withDb rowsDbPath schema do fetchFiltered (α := Author) (ts := [Author]) .tt (some 3)
  check ((← expectOk capped "capped fetch").size == 3) "the cap bounds the fetch"

def testFetchFilteredLimitBound : IO Unit := do
  -- `Int64.ofNat` wraps mod 2^64 and SQLite reads a negative LIMIT as
  -- *no limit*: an unguarded cap ≥ 2^63 silently unbounds the fetch
  -- (issue #58). `fetchFiltered` refuses loudly, at `Window.check`'s
  -- own boundary (`>= Int64.maxValue`, which refuses `Int64.maxValue`
  -- itself for a window limit too) so the two caps cannot diverge
  if ← rowsDbPath.pathExists then IO.FS.removeFile rowsDbPath
  discard <| expectOk (← withDb rowsDbPath schema do
    discard <| insert Author ⟨"Ada", 36⟩) "seed one author"
  expectErr (← withDb rowsDbPath schema do
    fetchFiltered (α := Author) (ts := [Author]) .tt (some (2^63))) "sqlite"
    "a 2^63 limit is refused, not wrapped to a negative LIMIT"
  expectErr (← withDb rowsDbPath schema do
    fetchFiltered (α := Author) (ts := [Author]) .tt (some (2^64))) "sqlite"
    "a 2^64 limit is refused, not wrapped to 0"
  -- Window.check refuses a window limit of `Int64.maxValue`; the bare
  -- cap shares that boundary
  expectErr (← withDb rowsDbPath schema do
    fetchFiltered (α := Author) (ts := [Author]) .tt (some Int64.maxValue.toNatClampNeg)) "sqlite"
    "an Int64.maxValue limit is refused, matching Window.check"
  let rows ← expectOk (← withDb rowsDbPath schema do
    fetchFiltered (α := Author) (ts := [Author]) .tt (some (Int64.maxValue.toNatClampNeg - 1)))
    "the largest acceptable limit still fetches"
  check (rows.size == 1) s!"the boundary limit still fetches, got {rows.size} rows"

def testCliArgNatBound : IO Unit := do
  -- registered-query parameters (CLI and HTTP args both) parse through
  -- `CliArg Nat`. Since LDB-18 a comparison bound above `natSqlMax` no
  -- longer wraps (it becomes a tautology or contradiction), and writes
  -- refuse it, so the argv boundary does not refuse large params (#80)
  check ((Cli.CliArg.parse (α := Nat) "0").toOption == some 0) "0 parses"
  check ((Cli.CliArg.parse (α := Nat) "9223372036854775807").toOption == some 9223372036854775807)
    "the largest Int64 still parses"
  for s in ["9223372036854775808", "18446744073709551616"] do
    check ((Cli.CliArg.parse (α := Nat) s).toOption == s.toNat?) s!"a Nat param beyond Int64 range parses: {s}"
  let (n, _) ← expectOk (← withDb rowsDbPath schema do
    Cli.popArg Nat "n" ["18446744073709551616"]) "popArg of 2^64"
  check (n == 18446744073709551616) "popArg carries the unwrapped Nat"
  -- row ids are refused beyond Int64 range: an id is stored, not compared
  check ((Cli.CliArg.parse (α := LeanDb.Id Author) "18446744073709551616").toOption.isNone)
    "a row id beyond Int64 range is refused"

def testModuleNameOk : IO Unit := do
  for s in ["Tickets", "tickets", "A.B.C", "_Private", "M1.Migrations", "a_b'c"] do
    check (Freeze.moduleNameOk s) s!"a plain dotted identifier is accepted: {s}"
  for s in ["/tmp/pwn", "../pwn", "a/b", "..", "a..b", "a./x", "1foo",
            "a b", "a-/x", "a\nb", "", ".", "a.", ".a", "a b.Migrations"] do
    check (!Freeze.moduleNameOk s) s!"a non-identifier module is refused: {s}"

/-- An inline field with a space in the name: legal for the derive, which
    builds syntax; the freeze text renderer would emit the binder
    with two tokens. -/
structure Sp where
  «a b» : Int64
  deriving Repr, LeanDb.Entity
def testFreezeNames : IO Unit := do
  -- plain identifiers and keywords (for columns) are accepted
  for s in ["user", "user_profile", "M1", "a_b'c"] do
    check (Freeze.freezeNameOk s false) s!"a plain identifier is accepted: {s}"
  for s in ["end", "structure", "rec"] do
    check (Freeze.freezeNameOk s true) s!"a keyword column is accepted: {s}"
  -- the shapes the freeze renderer cannot emit, from issue #35
  for s in ["1foo", "a b", "a b_w", "a-/x", "a\nb", "", "a.b", "«quoted»"] do
    check (!Freeze.freezeNameOk s false) s!"a non-identifier table name is refused: {s}"
  for s in ["1foo", "a b_w", "a\nb"] do
    check (!Freeze.freezeNameOk s true) s!"a non-identifier, non-keyword column is refused: {s}"
  -- end to end: a schema with a space-named column is refused by freeze
  let r := Freeze.checkNames [Entity.spec Sp]
  check (r.isOk == false) "a schema with a composite guillemet column is refused"
  match r with
  | .error m => check ((m.splitOn "a b").length > 1) s!"the refusal names the column, got {m}"
  | .ok _ => pure ()
  testEnsureColumnsRace
  testBackupSuffixChain
