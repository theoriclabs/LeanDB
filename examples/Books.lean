import LeanDb

open LeanDb

structure Book where
  title : String
  edition : Nat
  deriving Repr, BEq, Fact

def books : Table Book :=
  (Table.create Book "books").contentAddressed.indexCol "title" (·.title)

abbrev Catalog := Schema.of [books]

def editions : View Catalog String Nat := fun title =>
  (Query.fromTable books)
    |>.wherePred (where% (fun r => r.val.title == title))
    |>.requireIndex
    |>.count

def main : IO Unit := do
  let db ← Database.inMemory Catalog
  try
    let .ok _ ← db.tx (Tx.intern books ⟨"Types", 1⟩)
      | throw (IO.userError "insert failed")
    match ← db.query (editions "Types") with
    | .ok n => IO.println n
    | .error e => throw (IO.userError e.message)
  finally
    db.close
