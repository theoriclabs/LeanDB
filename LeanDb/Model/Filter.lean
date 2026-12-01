import LeanDb.Model.Resources

/-! # Portable column queries

Queries use generated direct field paths and scalar storage evidence. The scalar encoder
must agree with the field's SQL representation. Import this module to opt a new scalar
into queries without depending on a SQL backend. The built-in encodings cover checked
text, strings, booleans (0 or 1), naturals, epoch seconds, and default-scope references.
Derived closed enums use their SQL labels. An optional scalar column can also contain NULL.

Text comparisons use binary order. Prefix search is case-sensitive, and contains search
folds ASCII case. Both treat the needle as literal text. For a stable cursor walk, reuse
the filters and ordering and read from the same snapshot.
-/

namespace LeanDb.Model
open Ontology

inductive SqlScalarKind where
  | integer | text
  deriving BEq, Repr

/-- A non-null portable SQL scalar. Cursor values are validated again when used. -/
inductive SqlParam where
  | integer (value : Int)
  | text (value : String)
  deriving BEq, Repr

def SqlParam.validationError : SqlParam → Option String
  | .integer n =>
    if int64Min ≤ n && n ≤ int64Max then none else some "query integer is outside signed 64-bit range"
  | .text s =>
    if s.contains (Char.ofNat 0) then some "query text contains NUL" else none

private def parseCanonicalInt (raw : String) : Except String Int := do
  let some value := JsonWire.decimalInt? raw | throw "invalid query integer"
  if toString value != raw then throw "noncanonical query integer"
  return value

private def SqlParam.check (value : SqlParam) : Except String SqlParam :=
  match value.validationError with
  | none => .ok value
  | some why => .error why

instance : Domain SqlParam where
  typeId := ⟨"leandb", "SqlParam"⟩

/-- An integer on the wire is a decimal string so a JavaScript intermediary preserves it. -/
instance : Wire SqlParam where
  codec := {
    schema := .named (HasTypeId.typeId (α := SqlParam)) "1"
      (.variant [("integer", .string), ("text", .string)])
    encode := fun
      | .integer value => JsonWire.tagged "integer" (.str (toString value))
      | .text value => JsonWire.tagged "text" (.str value)
    decode := fun json => do
      JsonWire.object ["tag", "value"] json
      let raw ← JsonWire.stringField "value" json
      let decoded : Except String SqlParam := do
        match ← (JsonWire.stringField "tag" json).mapError (fun _ => "invalid scalar tag") with
        | "integer" => (SqlParam.integer <$> parseCanonicalInt raw) >>= SqlParam.check
        | "text" => (SqlParam.text raw).check
        | _ => throw "invalid scalar tag"
      match decoded with
      | .ok value => pure value
      | .error why => Validation.fail "decode.invalid_query_scalar" [] [("detail", why)]
  }

def SqlParam.checkedInteger (value : Int) : Except String (Option SqlParam) :=
  let param := SqlParam.integer value
  match param.validationError with
  | none => .ok (some param)
  | some why => .error why

def SqlParam.kind : SqlParam → SqlScalarKind
  | .integer _ => .integer
  | .text _ => .text

def SqlParam.compare : SqlParam → SqlParam → Ordering
  | .integer a, .integer b => Ord.compare a b
  | .text a, .text b => Ord.compare a b
  | .integer _, .text _ => .lt
  | .text _, .integer _ => .gt

/-- Portable query, sort, and distinct evidence. An instance encodes values as their
    physical SQL INTEGER or TEXT, with `none` meaning SQL NULL. The backend's column
    codec must use the same encoding. Instances for new scalars are deliberate opt-ins. -/
class SqlScalar (V : Type) where
  kind : SqlScalarKind
  encode : V → Except String (Option SqlParam)
  nullable : Bool := false

/-- Text search is available only on opted-in text columns. Its needle is a literal String. -/
class SqlText (V : Type) : Prop where
  textColumn : True

@[instance_reducible] private def textScalar (value : V → String) : SqlScalar V :=
  ⟨.text, fun v => .ok (some (.text (value v))), false⟩

/-- A derived closed enum uses its constructor tag as both its wire and physical SQL label. -/
@[instance_reducible] def SqlScalar.closedEnum [Wire V] : SqlScalar V where
  kind := .text
  encode value := match (Wire.codec (α := V)).encode value with
    | .str tag => .ok (some (.text tag))
    | _ => .error "closed enum has no scalar label"

instance : SqlScalar String := textScalar id
instance : SqlScalar Name := textScalar Name.value
instance : SqlScalar Title := textScalar Title.value
instance : SqlScalar Text := textScalar Text.value
instance : SqlScalar Email := textScalar Email.value

instance : SqlText String := ⟨trivial⟩
instance : SqlText Name := ⟨trivial⟩
instance : SqlText Title := ⟨trivial⟩
instance : SqlText Text := ⟨trivial⟩
instance : SqlText Email := ⟨trivial⟩
instance [SqlText V] : SqlText (Option V) := ⟨trivial⟩

instance : SqlScalar Nat := ⟨.integer, fun n => SqlParam.checkedInteger (Int.ofNat n), false⟩
/-- `0`/`1` are always in signed 64-bit range: encoded directly, with no range check, so the
    instance is LeanJS-portable. -/
instance : SqlScalar Bool := ⟨.integer, fun b => .ok (some (.integer (if b then 1 else 0))), false⟩
instance : SqlScalar Instant := ⟨.integer, fun t => SqlParam.checkedInteger t.value, false⟩
instance [HasTypeId T] : SqlScalar (Ref T) where
  kind := .integer
  encode ref := do
    if ref.scope.value != "default" then throw "identity.storage_scope_mismatch"
    let some n := ref.key.toInt? | throw "identity.invalid_key"
    SqlParam.checkedInteger n

instance [SqlScalar V] : SqlScalar (Option V) where
  kind := SqlScalar.kind (V := V)
  encode := fun value => match value with
    | none => .ok none
    | some v => SqlScalar.encode v
  nullable := true

/-- The path is a direct field declared by an entity. Generated by `deriving Entity`. -/
class DeclaredQueryColumn {T V : Type} (path : FieldPath T V) : Prop where
  declared : True

/-- A selectable scalar field with storage evidence anchored to the request's entity. -/
structure QueryColumn (resources : StorageResources) {T : Type} (storage : resources.entity T)
    (V : Type) where
  private mk ::
  path : FieldPath T V
  witness : resources.column storage path
  scalar : SqlScalar V

def QueryColumn.of {resources : StorageResources} {storage : resources.entity T}
    (path : FieldPath T V) [DeclaredQueryColumn path] [Wire V] [scalar : SqlScalar V]
    [HasColumnResource resources T V storage path] : QueryColumn resources storage V :=
  ⟨path, HasColumnResource.witness, scalar⟩

def QueryColumn.validate (column : QueryColumn resources storage V) :
    Option SqlParam → Except String Unit
  | none => unless column.scalar.nullable do throw "query column cannot be NULL"
  | some value => do
    unless value.kind == column.scalar.kind do throw "query scalar has the wrong SQL type"
    if let some why := value.validationError then throw why

def QueryColumn.encode (column : QueryColumn resources storage V) (value : V) :
    Except String (Option SqlParam) := do
  let param ← column.scalar.encode value
  column.validate param
  return param

inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving BEq, Repr

/-- A predicate operand shares the field's Lean type. Text operations have a literal needle. -/
inductive FilterOp (V : Type) where
  | eq (value : V)
  | ne (value : V)
  | lt (value : V)
  | le (value : V)
  | gt (value : V)
  | ge (value : V)
  | likePrefix [SqlText V] (needle : String)
  | ilikeContains [SqlText V] (needle : String)

inductive ScalarPredicate where
  | compare (op : CmpOp) (value : Option SqlParam)
  | likePrefix (needle : String)
  | ilikeContains (needle : String)

/-- Equality is null-safe. Ordered comparisons and text predicates only match non-null values. -/
def ScalarPredicate.matches (predicate : ScalarPredicate) (actual : Option SqlParam) : Bool :=
  match predicate, actual with
  | .compare .eq expected, actual => actual == expected
  | .compare .ne expected, actual => actual != expected
  | .compare op (some expected), some actual =>
    let order := actual.compare expected
    match op with
    | .lt => order == .lt
    | .le => order.isLE
    | .gt => order == .gt
    | .ge => order.isGE
    | .eq => order == .eq
    | .ne => order != .eq
  | .likePrefix needle, some (.text actual) => actual.startsWith needle
  | .ilikeContains needle, some (.text actual) => actual.toLower.contains needle.toLower
  | _, _ => false

def FilterOp.encode (op : FilterOp V) (column : QueryColumn resources storage V) :
    Except String ScalarPredicate :=
  let pattern := fun needle => column.validate (some (.text needle))
  match op with
  | .eq value => .compare .eq <$> column.encode value
  | .ne value => .compare .ne <$> column.encode value
  | .lt value => .compare .lt <$> column.encode value
  | .le value => .compare .le <$> column.encode value
  | .gt value => .compare .gt <$> column.encode value
  | .ge value => .compare .ge <$> column.encode value
  | @FilterOp.likePrefix _ _ needle => (pattern needle).map fun () => .likePrefix needle
  | @FilterOp.ilikeContains _ _ needle => (pattern needle).map fun () => .ilikeContains needle

/-- A typed predicate over one evidenced direct column. A filter list is a conjunction. -/
structure ColFilter (resources : StorageResources) {T : Type} (storage : resources.entity T) where
  private mk ::
  {Value : Type}
  column : QueryColumn resources storage Value
  op : FilterOp Value

def ColFilter.on {resources : StorageResources} {storage : resources.entity T}
    (path : FieldPath T V) [DeclaredQueryColumn path] [Wire V] [SqlScalar V]
    [HasColumnResource resources T V storage path] (op : FilterOp V) :
    ColFilter resources storage :=
  ⟨QueryColumn.of path, op⟩

/-- Equality on an owner column (`view% … principal := owner`) whose value type has scalar
    query evidence but deliberately no `Wire` (an opaque principal digest such as `Subject`).
    The column can be filtered on, never projected or published. -/
def ColFilter.principal {resources : StorageResources} {storage : resources.entity T}
    (path : FieldPath T V) [DeclaredQueryColumn path] [scalar : SqlScalar V]
    [HasColumnResource resources T V storage path] (owner : V) :
    ColFilter resources storage :=
  ⟨⟨path, HasColumnResource.witness, scalar⟩, .eq owner⟩

inductive OrderDir where
  | asc | desc
  deriving BEq, Repr

instance : Domain OrderDir where
  typeId := ⟨"leandb", "OrderDir"⟩
  cases := ["asc", "desc"]

instance : Wire OrderDir where
  codec := enumCodec (HasTypeId.typeId (α := OrderDir)) [("asc", .asc), ("desc", .desc)]
    (fun | .asc => "asc" | .desc => "desc")

def OrderDir.compareValues (dir : OrderDir) : Option SqlParam → Option SqlParam → Ordering
  | none, none => .eq
  | none, some _ => .gt
  | some _, none => .lt
  | some a, some b => if dir == .asc then a.compare b else b.compare a

def OrderDir.compareKeys (dir : OrderDir) (a b : Option SqlParam × Nat) : Ordering :=
  let values := dir.compareValues a.1 b.1
  if values != .eq then values
  else if dir == .asc then compare a.2 b.2 else compare b.2 a.2

/-- Keyset order by one evidenced scalar column, followed by the numeric row ID in the
    same direction. NULL sorts last in both directions. -/
structure OrderSpec (resources : StorageResources) {T : Type} (storage : resources.entity T) where
  private mk ::
  {Value : Type}
  column : QueryColumn resources storage Value
  dir : OrderDir

def OrderSpec.byColumn {resources : StorageResources} {storage : resources.entity T}
    (path : FieldPath T V) [DeclaredQueryColumn path] [Wire V] [SqlScalar V]
    [HasColumnResource resources T V storage path] (dir : OrderDir) :
    OrderSpec resources storage :=
  ⟨QueryColumn.of path, dir⟩

/-- Resume the same query after the given scalar and numeric identity. A missing sort value
    represents SQL NULL. The identity need no longer be present in the table. -/
structure PageCursor where
  sortVal : Option SqlParam
  lastId : String
  deriving BEq, Repr

private def PageCursor.parseId (raw : String) : Except String Nat := do
  let some id := JsonWire.decimalNat? raw | throw "invalid query cursor ID"
  if id == 0 || id > int64Max.toNat || toString id != raw then
    throw "invalid query cursor ID"
  return id

def PageCursor.validate (cursor : PageCursor) (column : QueryColumn resources storage V) :
    Except String Nat := do
  column.validate cursor.sortVal
  PageCursor.parseId cursor.lastId

private def cursorHexDigit (value : Nat) : Char :=
  Char.ofNat (if value < 10 then 48 + value else 87 + value)

private def readCursorHexDigit (char : Char) : Except String Nat :=
  let n := char.toNat
  if 48 ≤ n && n ≤ 57 then .ok (n - 48)
  else if 97 ≤ n && n ≤ 102 then .ok (n - 87)
  else .error "invalid query cursor text"

/-- `v1.` text keys: lowercase hex of the UTF-8 bytes. Decoded for old bookmarks only. -/
private def decodeCursorTextV1 (raw : String) : Except String String := do
  let (hi, bytes) ← raw.toList.foldlM (fun (hi, bytes) char => do
    let digit ← readCursorHexDigit char
    match hi with
    | none => pure (some digit, bytes)
    | some hi => pure (none, bytes.push (UInt8.ofNat (16 * hi + digit))))
    (none, ByteArray.empty)
  if hi.isSome then throw "invalid query cursor text length"
  let some result := String.fromUTF8? bytes | throw "invalid UTF-8 in query cursor"
  return result

/-- `v2.` text keys: the decimal Unicode scalar value of each character, joined by `-`.
    No UTF-8 byte operation is involved, so LeanJS computes the same token, and the token
    stays within `[A-Za-z0-9.-]`. -/
private def encodeCursorTextV2 (value : String) : String :=
  String.intercalate "-" (value.toList.map fun char => toString char.toNat)

private def decodeCursorTextV2 (raw : String) : Except String String := do
  if raw.isEmpty then return ""
  let chars ← (raw.splitOn "-").mapM fun part => do
    let some code := JsonWire.decimalNat? part | throw "invalid query cursor text"
    if toString code != part then throw "noncanonical query cursor text"
    unless code.isValidChar do throw "invalid Unicode scalar in query cursor"
    return Char.ofNat code
  return String.ofList chars

/-- Versioned URL-safe token. Treat it as an opaque bookmark and reuse the same query
    parameters. Emits `v2.` tokens (text keys as decimal Unicode scalar values); `v1.` tokens
    (text keys as UTF-8 hex) still decode. -/
def PageCursor.toToken (cursor : PageCursor) : String :=
  let header := "v2." ++ cursor.lastId ++ "."
  match cursor.sortVal with
  | none => header ++ "n"
  | some (.integer value) => header ++ "i." ++ toString value
  | some (.text value) => header ++ "t." ++ encodeCursorTextV2 value

/-- The `v1.` token of a cursor, for compatibility tests and old bookmarks. -/
def PageCursor.toTokenV1 (cursor : PageCursor) : String :=
  let header := "v1." ++ cursor.lastId ++ "."
  match cursor.sortVal with
  | none => header ++ "n"
  | some (.integer value) => header ++ "i." ++ toString value
  | some (.text value) =>
    header ++ "t." ++ String.ofList (value.toUTF8.data.toList.flatMap fun byte =>
      [cursorHexDigit (byte.toNat / 16), cursorHexDigit (byte.toNat % 16)])

def PageCursor.ofToken (token : String) : Except String PageCursor := do
  let make := fun lastId sortVal => do
    discard <| PageCursor.parseId lastId
    discard <| sortVal.mapM SqlParam.check
    return { lastId, sortVal }
  match token.splitOn "." with
  | ["v2", lastId, "n"] | ["v1", lastId, "n"] => make lastId none
  | ["v2", lastId, "i", value] | ["v1", lastId, "i", value] =>
    make lastId (some (.integer (← parseCanonicalInt value)))
  | ["v2", lastId, "t", value] => make lastId (some (.text (← decodeCursorTextV2 value)))
  | ["v1", lastId, "t", value] => make lastId (some (.text (← decodeCursorTextV1 value)))
  | _ => throw "invalid query cursor token"

instance : Domain PageCursor where
  typeId := ⟨"leandb", "PageCursor"⟩

instance : Wire PageCursor where
  codec := (Codec.string.checked (fun token =>
    match PageCursor.ofToken token with
    | .ok cursor => pure cursor
    | .error why => Validation.fail "decode.invalid_query_cursor" [] [("detail", why)])
    PageCursor.toToken).named (HasTypeId.typeId (α := PageCursor))

/-- The paging controls of a view's parameters (`view% … page := .cursor …` generates the
    instance for `X.Params`): ordering and cursor lenses for UI layers. Changing the order or the
    direction resets the cursor, since a cursor resumes only the ordering it came from. -/
class PagedParams (P : Type) (O : outParam Type) where
  order : P → O
  dir : P → OrderDir
  limit : P → Nat
  cursor : P → Option PageCursor
  setOrder : P → O → OrderDir → P
  setCursor : P → Option PageCursor → P

structure PageResult (A : Type) where
  rows : Array A
  nextCursor : Option PageCursor
  totalCount : Option Nat := none
  deriving Repr, BEq

instance [HasTypeId A] : Domain (PageResult A) where
  typeId :=
    let row := HasTypeId.typeId (α := A)
    ⟨"leandb", s!"PageResult<{row.packageName}/{row.name}>"⟩

instance [Wire A] : Wire (PageResult A) where
  codec :=
    let fields : RecordFields (PageResult A) (PageResult A) :=
      ((RecordFields.field "rows" (Codec.array Wire.codec) PageResult.rows).map PageResult.mk
        |>.apply (RecordFields.field "nextCursor" (Codec.option Wire.codec) PageResult.nextCursor))
        |>.apply (RecordFields.field "totalCount" (Codec.option Codec.nat) PageResult.totalCount)
    { schema := .record fields.schema
      encode := fun value => .mkObj (fields.encode value)
      decode := fun value => do
        JsonWire.object (fields.schema.map Prod.fst) value
        fields.decode value }

def PageResult.map (page : PageResult A) (f : A → B) : PageResult B :=
  { page with rows := page.rows.map f }

def maxPageLimit : Nat := 500

/-- Take the requested rows and use one lookahead row to decide whether to emit a cursor. -/
def PageResult.ofWindow (limit : Nat) (rows : Array A) (cursor : A → Except String PageCursor) :
    Except String (PageResult A) := do
  if limit == 0 then return { rows := #[], nextCursor := none }
  let visible := rows.extract 0 limit
  let nextCursor ← if rows.size > limit then visible.back?.mapM cursor else pure none
  return { rows := visible, nextCursor }

end LeanDb.Model
