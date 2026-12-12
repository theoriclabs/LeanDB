import LeanDb

namespace Tests.Catalog
open LeanDb

structure Edition where
  title : String
  version : Nat
  deriving Repr, BEq, Inhabited, Fact

structure Review where
  book : RowId Edition
  version : Nat
  opinion : Option String
  deriving Repr, BEq, Inhabited, Fact

def byTitleVersion : KeySpec Edition (String × Nat) :=
  (KeySpec.col "title" (·.title)).pair (KeySpec.col "version" (·.version))

def books : Table Edition :=
  (Table.create Edition "editions").contentAddressed.unique "by_title_version" byTitleVersion

def reviews : Table Review :=
  (Table.create Review "reviews")
    |>.indexCol "opinion" (·.opinion)
    |>.fkWhere "same_version_v1" "book" (·.book) books (fun r b => r.version == b.version)

abbrev Catalog := Schema.of [books, reviews]

def reviewCount : View Catalog (RowId Edition) Nat := fun id => do
  if (← Query.getRow books id).isNone then return 0
  ((Query.fromTable reviews).wherePred (where% (fun r => r.val.book == id))).count

private def expect (r : Except DbError α) : IO α :=
  match r with
  | .ok a => pure a
  | .error e => throw <| IO.userError e.message

private def check (ok : Bool) (detail : String) : IO Unit :=
  unless ok do throw <| IO.userError s!"catalog: {detail}"

def run (db : Database Catalog) : IO Unit := do
  let a ← expect (← db.tx (Tx.intern books ⟨"A", 1⟩))
  let b ← expect (← db.tx (Tx.intern books ⟨"A", 2⟩))
  let a' ← expect (← db.tx (Tx.intern books a.val))
  check (a == a' && a.id != b.id) "intern did not preserve identity"
  let .error (.readOnly _) ← db.tx (Tx.update! books a.id a.rev b.val)
    | throw <| IO.userError "immutable update allowed"
  let .error (.readOnly _) ← db.tx (Tx.deleteRow books b.id)
    | throw <| IO.userError "immutable delete allowed"
  let .error (.foreignKeyViolation ..) ← db.tx (do
    let _ ← Tx.insert! reviews ⟨a.id, 1, none⟩
    Tx.insert! reviews ⟨b.id, 1, none⟩)
    | throw <| IO.userError "invalid version accepted"
  check ((← expect (← db.query (Query.fromTable reviews).count)) == 0) "incomplete rollback"
  let first ← expect (← db.tx (Tx.insert! reviews ⟨a.id, 1, none⟩))
  let _ ← expect (← db.tx (Tx.insert! reviews ⟨a.id, 1, some "yes"⟩))
  let .error (.foreignKeyViolation ..) ← db.tx (Tx.update! reviews first.id first.rev ⟨a.id, 2, none⟩)
    | throw <| IO.userError "invalid update accepted"
  let (n, active) ← expect (← db.queryWithMask (reviewCount a.id))
  let (m, skipped) ← expect (← db.queryWithMask (reviewCount ⟨999⟩))
  check (n == 2 && active.names == #["editions", "reviews"] && m == 0 && skipped.names == #["editions"]) "branch masks"
  let byIds ← expect (← db.query (Query.getMany books #[b.id, ⟨999⟩, a.id, b.id]))
  let handle := books.handleOf "by_title_version" byTitleVersion
  let byKeys ← expect (← db.query (Query.getByMany books handle #[("A",2), ("X",1), ("A",1), ("A",2)]))
  check (byIds == #[some b, none, some a, some b] && byKeys == byIds) "ordered lookup"
  let large ← expect (← db.query (Query.getMany books (Array.replicate 901 b.id)))
  check (large == Array.replicate 901 (some b)) "batch boundary"
  let page := (Query.fromTable books).pageAfter (·.val.title) (some ("A", a.id)) 1
  check ((← expect (← db.query page.rows)) == #[b]) "cursor tie"
  let p := (Query.fromTable reviews).wherePred (where% (fun r => !(r.val.opinion == some "yes")))
  check ((← expect (← db.query p.count)) == 1) "negated nullable count"
  check (← expect (← db.query p.existsAny)) "existence"
  check (!(← expect (← db.query (p.limit 0).existsAny))) "zero limit"
  check ((← expect (← db.query (p.filter (fun _ => false)).count)) == 0) "residual filter"
  let snapshot ← expect (← db.dumpWorld)
  let restored ← expect (World.loadJson Catalog snapshot.saveJson)
  check ((← expect (restored.runQueryWithMask (reviewCount a.id))) == (n, active)) "portable view"
  let .error (.backend "snapshot.schema" _) := World.loadJson (Schema.of [books]) snapshot.saveJson
    | throw <| IO.userError "snapshot schema mismatch accepted"
  db.close

end Tests.Catalog
