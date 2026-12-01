import TestsEngine.Fixtures

/-! Pure tests: column codecs, the derived spec, `sortBy`. -/

open LeanDb

/-! ## Pure tests -/

def roundtrip [ColCodec α] [BEq α] (a : α) : Bool :=
  match fromCol (toCol a) with
  | .ok b => a == b
  | .error _ => false

def testCodecs : IO Unit := do
  check (roundtrip (42 : Int64)) "Int64 roundtrip"
  check (roundtrip (7 : Nat)) "Nat roundtrip"
  check (roundtrip true && roundtrip false) "Bool roundtrip"
  check (roundtrip "quote \" and unicode λ") "String roundtrip"
  check (roundtrip (some (3 : Nat)) && roundtrip (none : Option Nat)) "Option roundtrip"
  check ((fromCol (α := Nat) (.int (-1))).isOk == false) "negative Nat must fail decode"
  check ((fromCol (α := Bool) (.int 2)).isOk == false) "Bool 2 must fail decode"
  check ((fromCol (α := String) (.int 5)).isOk == false) "String from INTEGER must fail"
  check ((fromCol (α := UInt16) (.int 65535)).toOption == some 65535)
    "UInt16 maximum must decode"
  check ((fromCol (α := UInt16) (.int 65536)).isOk == false)
    "UInt16 size must not wrap to zero"
  check ((fromCol (α := UInt32) (.int 4294967295)).toOption == some 4294967295)
    "UInt32 maximum must decode"
  check ((fromCol (α := UInt32) (.int 4294967296)).isOk == false)
    "UInt32 size must not wrap to zero"
  -- JSON true/false is a Bool, not a silent 0/1 for every INTEGER (#37)
  let age := columnSpec "age" Nat
  check ((Col.fromJson age (Lean.Json.bool false)).isOk == false)
    "JSON false is refused on a Nat INTEGER column"
  check ((Col.fromJson age (Lean.Json.bool true)).isOk == false)
    "JSON true is refused on a Nat INTEGER column"
  let on := columnSpec "on" Bool
  check (on.boolCodec) "the Bool column is marked as a bool codec"
  check ((Col.fromJson on (Lean.Json.bool true)).toOption == some (.int 1))
    "JSON true is accepted on a Bool column"
  check ((Col.fromJson on (Lean.Json.bool false)).toOption == some (.int 0))
    "JSON false is accepted on a Bool column"

def testDerivedSpec : IO Unit := do
  check (Entity.tableName Author == "author") "table name snake_case"
  let cols := Entity.columns Book
  check (cols.map (·.name) == #["title", "author", "rating"]) "Book column names"
  check ((cols.getD 1 default).fkTable == some "author") "Ref column carries FK target"
  check ((cols.getD 2 default).nullable == true) "Option column is nullable"
  check ((cols.getD 0 default).nullable == false) "plain column is NOT NULL"
  let a : Author := ⟨"Ada", 36⟩
  let rt : Except DbError Author := Entity.decode (Entity.encode a)
  check (rt.toOption.map (·.name) == some "Ada") "entity encode/decode roundtrip"
  check (((Entity.decode #[.int 1] : Except DbError Author)).isOk == false)
    "wrong column count must fail decode"
  let missingFk := validateSchema [Entity.spec Book]
  check (missingFk.isOk == false) "schema rejects a reference to an omitted table"
  let duplicate := validateSchema [Entity.spec Author, Entity.spec Author]
  check (duplicate.isOk == false) "schema rejects duplicate table names"
  let sameName : TableSpec :=
    ⟨"author", #[{ name := "other", sqlType := .text, nullable := false, fkTable := none }], #[], none⟩
  match collidingTable? [Entity.spec Author, sameName] with
  | some (a, b) =>
      check (a.toLower == "author" && b.toLower == "author")
        "unequal specs that share a name collide"
  | none => throw <| IO.userError "FAIL: colliding author specs must be reported"
  check ((collidingTable? [Entity.spec Author, Entity.spec Author]).isNone)
    "the same spec listed twice is not an unequal collision"
  let upper : TableSpec := { sameName with name := "Author" }
  check ((collidingTable? [Entity.spec Author, upper]).isSome)
    "case-folded table names collide"
  let reserved : TableSpec := ⟨"_leandb_user", #[], #[], none⟩
  check ((validateSchema [reserved]).isOk == false) "schema rejects the internal table prefix"
  -- LEP-0002 stage 1: field symbols
  check (Entity.fields (α := Author) == #[.name, .age]) "one symbol per field, in order"
  check ((Entity.fields (α := Book)).map Entity.fieldName == #["title", "author", "rating"])
    "fieldName follows declaration order"
  check ((Entity.fields (α := Book)).all fun f => Entity.fieldOfName? Book (Entity.fieldName f) == some f)
    "fieldName round-trips through fieldOfName?"
  check ((Entity.fieldOfName? Author "nope").isNone) "unknown column has no symbol"
  check ((Entity.fields (α := Marker)).isEmpty) "zero-field entity has no symbols"
  check (Entity.get (α := Author) Author.Field.age a == 36) "get reads a field through its symbol"
  -- `columns` is now computed from `fieldSpec`; the DDL it yields is what
  -- the stored `columns` array produced before (goldens captured then)
  check ((Entity.spec Author).ddl ==
      "CREATE TABLE IF NOT EXISTS \"author\" (id INTEGER PRIMARY KEY AUTOINCREMENT, \"name\" TEXT NOT NULL, \"age\" INTEGER NOT NULL)")
    s!"author DDL golden, got {(Entity.spec Author).ddl}"
  check ((Entity.spec Book).ddl ==
      "CREATE TABLE IF NOT EXISTS \"book\" (id INTEGER PRIMARY KEY AUTOINCREMENT, \"title\" TEXT NOT NULL, \"author\" INTEGER NOT NULL REFERENCES \"author\"(id) ON DELETE RESTRICT ON UPDATE RESTRICT, \"rating\" REAL)")
    s!"book DDL golden, got {(Entity.spec Book).ddl}"
  check ((Entity.spec Marker).ddl ==
      "CREATE TABLE IF NOT EXISTS \"marker\" (id INTEGER PRIMARY KEY AUTOINCREMENT)")
    s!"marker DDL golden, got {(Entity.spec Marker).ddl}"

-- `get` through the symbol is typed by the field's declared type
example : (Entity.get (α := Author) Author.Field.age ⟨"Ada", 36⟩ : Nat) = 36 := rfl

def testSortBy : IO Unit := do
  let xs := #[(3, "c"), (1, "b"), (1, "a"), (2, "z")]
  let byFst : SortBy (Nat × String) := .key (·.1)
  let both : SortBy (Nat × String) := .andThen (.key (·.1)) (.desc (.key (·.2)))
  check ((xs.qsort (fun a b => (byFst.ord a b).isLT)).map (·.1) == #[1, 1, 2, 3]) "key sort"
  check ((xs.qsort (fun a b => (both.ord a b).isLT)) == #[(1, "b"), (1, "a"), (2, "z"), (3, "c")])
    "andThen + desc sort"
