import LeanDb

/-! # Example 4: Contacts — `Epistemic α`, Residual Lean Predicates, & 2-Hop Graph Joins -/

namespace Examples.Contacts

open LeanDb

structure Person where
  handle  : String
  org     : String
  role    : Epistemic String
  company : Epistemic String
  tags    : Array String
  deriving Repr, BEq, Fact

structure Edge where
  fromId   : RowId Person
  toId     : RowId Person
  strength : Fin 6
  kind     : String
  deriving Repr, BEq, Fact

def people : Table Person :=
  (Table.create Person "people")
    |>.uniqueCol "handle" (·.handle)
    |>.indexCol "org" (·.org)

def edges : Table Edge :=
  (Table.create Edge "edges")
    |>.fk "fromId" (·.fromId) people
    |>.fk "toId" (·.toId) people

abbrev ContactsSchema : Schema := Schema.of [people, edges]

/-- Pure Lean domain predicate over `Epistemic` provenance — runs residually inside `where%`! -/
def isEngineDesignPartner (p : Person) : Bool :=
  match p.role with
  | .verified r _ _ =>
    (r == "VP Engineering" || r == "CTO" || r == "Principal Engineer") && p.tags.contains "gpu"
  | _ => false

/-- Indexed lookup by `org` combined with residual Lean `isEngineDesignPartner` predicate. -/
def designPartnersInOrg : View ContactsSchema String (Array (Row Person)) := fun orgName =>
  (Query.fromTable people)
    |>.wherePred (where% (fun r => r.val.org == orgName && isEngineDesignPartner r.val))
    |>.requireIndex
    |>.rows

/-- 2-hop warm-intro paths from `me` to verified engine design partners in `targetOrg`. -/
def warmIntroPaths : View ContactsSchema (RowId Person × String) (Array (Row Person × Row Person)) := fun (me, targetOrg) => do
  -- Hop 1: people `me` directly knows (`strength >= 3`)
  let hop1 ← (Query.fromTable edges)
    |>.wherePred (where% (fun e => e.val.fromId == me))
    |>.requireIndex
    |>.filter (fun e => e.val.strength.val ≥ 3)
    |>.join people (on% (fun e p => e.val.toId == p.id))
    |>.requireIndex
    |>.select (·.2)
  -- Hop 2: connectors who know a verified design partner in `targetOrg`
  let mut paths : Array (Row Person × Row Person) := #[]
  for connector in hop1 do
    let targets ← (Query.fromTable edges)
      |>.wherePred (where% (fun e => e.val.fromId == connector.id))
      |>.requireIndex
      |>.join people (on% (fun e p => e.val.toId == p.id))
      |>.requireIndex
      |>.whereRight (where% (fun p => p.val.org == targetOrg && isEngineDesignPartner p.val))
      |>.select (·.2)
    for tgt in targets do
      paths := paths.push (connector, tgt)
  return paths

end Examples.Contacts
