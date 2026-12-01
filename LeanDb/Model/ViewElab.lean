import LeanDb.Model.Deriving

/-! `view%` declares a wire row, closed ordering choices, typed equality parameters,
and a bounded keyset query (or a single-row lookup).

```lean
view% VerifiedBenchmarks from KernelRun where
  join := [k : Kernel on kernel, c : BenchmarkCampaign on campaign]
  fields := [id, hardware, actualNs, simulatedNs, slug := k.slug, simulatorSha := c.simulatorSha]
  derived := [errorPct := pctError actualNs simulatedNs]
  where := [publishOnWeb == true, isLatest == true, status == .verified]
  filterBy := [hardware : Hardware]
  orderBy := [absErrorBps, actualNs]
  defaultOrder := .asc .absErrorBps
  page := .cursor (defaultLimit := 40, maxLimit := 100, count := true)
  requireIndex := true
```

**Read set (the security boundary).** A view reads exactly the columns it names: `fields`, the
inputs of `derived` terms, `where`, `principal`, `filterBy`, `orderBy`, and the join keys.
Every one of them needs a declared column path (`DeclaredQueryColumn`) and a `Wire` codec, so a
server-only column (`PasswordHash`, an opaque principal) is a compile error; columns used in
`where`, `filterBy` or `orderBy` also need `SqlScalar`. The wire row is exactly
`fields ∪ derived`. The `principal := c` column is the one exception to `Wire`: it is bound
from the actor as the query's first argument, filtered on, and never projected.

Clauses:
* `join := [k : Kernel on kernel, …]`: each key is a `Ref U` field of the base entity (INNER
  JOIN) or an `Option (Ref U)` field (LEFT JOIN, joined fields wrapped in `Option`, already
  optional fields single-layer). Joined columns can be projected, never filtered or ordered.
* `fields`: `col`, `k.col` (projected as `k_col`), or `name := k.col` / `name := col`.
* `derived := [name := term]`: free identifiers naming base columns or projected names are the
  term's inputs (they shadow globals); the result needs `Wire`; it runs after the fetch on
  every backend and must be LeanJS-portable (no `IO`, `partial`, `implemented_by`, `@[extern]`).
* `where := [col == closedTerm]`: static equalities; each counts as a leading equality column
  in index checks.
* `page := .cursor (defaultLimit := n, maxLimit := m, count := true)` is a keyset page
  (`count` adds a `queryCount` over the same predicates and fills `totalCount`);
  `.byId` takes `id : Ref Base`; `.byKey c` takes the fields of `constraint Base.c : unique …`.
  Both return `Query (Option X)`; a row hidden by `where`/`principal` reads as `none`.
* `requireIndex := true`: every filter combination needs an index prefix of (where columns ∪
  present filters, in any order) followed by each order column. The default is to warn.
* `prune := true` (default `false`): select only the columns the row constructor consumes
  (and drop a LEFT JOIN whose only projected column is the target's identity). Never changes
  the row type, count, order or cursor; without it the statement selects the whole read set.

Generated (ordinary declarations): `X`, `X.OrderField`, `X.Params`, `X.Filter`, `X.Plan`,
`X.plan`, `X.Plan.where`, `X.Plan.orderBy`, `X.Plan.run`, `X.query`, and a
`PagedParams X.Params X.OrderField` instance for `.cursor`; `X.Key` and `X.query` for
`.byId`/`.byKey`. With `import LeanDb.Model`, `X.query` is a portable `Query`; run
`derive_requirements X.query` to use it with SQL interpreters. With `import LeanDb.Native`, a
schema-native (`schema%`) entity supports the v0.10 clauses, generating a typed `Read` and an
`X.plan` consumable by `LeanDb.Postgres.viewPage`. -/

namespace LeanDb.ViewElab

open Lean Meta Elab Command
open LeanDb.Model.Deriving (full sourceOf constraintDeclarations indexDeclarations)

declare_syntax_cat viewJoinArg
syntax ident " : " ident &"on " ident : viewJoinArg

declare_syntax_cat viewFieldArg
syntax ident (" := " ident)? : viewFieldArg

declare_syntax_cat viewWhereArg
syntax ident " == " term:max : viewWhereArg

declare_syntax_cat viewDerivedArg
syntax ident " := " term : viewDerivedArg

declare_syntax_cat viewFilterArg
syntax ident " : " term : viewFilterArg

declare_syntax_cat viewPage
syntax "." &"cursor" " (" &"defaultLimit " ":= " num ", " &"maxLimit " ":= " num
  (", " &"count " ":= " ident)? ")" : viewPage
syntax "." &"byId" : viewPage
syntax "." &"byKey " ident : viewPage

syntax (name := viewCmd) (docComment)? "view% " ident &"from " ident " where"
  (ppIndent(ppLine &"join " ":= " "[" viewJoinArg,* "]"))?
  ppIndent(ppLine &"fields " ":= " "[" viewFieldArg,* "]")
  (ppIndent(ppLine &"join " ":= " "[" viewJoinArg,* "]"))?
  (ppIndent(ppLine &"derived " ":= " "[" viewDerivedArg,* "]"))?
  (ppIndent(ppLine "where " ":= " "[" viewWhereArg,* "]"))?
  (ppIndent(ppLine &"principal " ":= " ident))?
  (ppIndent(ppLine &"filterBy " ":= " "[" viewFilterArg,* "]"))?
  (ppIndent(ppLine &"orderBy " ":= " "[" ident,* "]"))?
  (ppIndent(ppLine &"defaultOrder " ":= " "." ident "." ident))?
  ppIndent(ppLine &"page " ":= " viewPage)
  (ppIndent(ppLine &"requireIndex " ":= " term:max))?
  (ppIndent(ppLine &"prune " ":= " term:max))? : command

structure Join where
  alias : Ident
  target : Name
  key : Ident
  deriving Inhabited

/-- `col`, `k.col`, or `name := k.col`. -/
structure FieldDecl where
  rename : Option Ident
  source : Ident
  deriving Inhabited

inductive PageKind where
  | cursor (defaultLimit maxLimit : Nat) (count : Bool)
  | byId
  | byKey (constraint : Ident)

structure Declaration where
  /-- The doc comment, attached to the generated row type. -/
  doc : Option String := none
  name : Ident
  owner : Name
  joins : Array Join
  fields : Array FieldDecl
  derived : Array (Ident × Term) := #[]
  wheres : Array (Ident × Term) := #[]
  principal : Option Ident := none
  filters : Array (Ident × Term)
  orders : Array Ident
  defaultDir : Ident
  defaultOrder : Ident
  page : PageKind
  requireIndex : Bool
  prune : Bool := false

def Declaration.isCursor (decl : Declaration) : Bool :=
  match decl.page with
  | .cursor .. => true
  | _ => false

def Declaration.defaultLimit (decl : Declaration) : Nat :=
  match decl.page with
  | .cursor defaultLimit _ _ => defaultLimit
  | _ => 1

def Declaration.maxLimit (decl : Declaration) : Nat :=
  match decl.page with
  | .cursor _ maxLimit _ => maxLimit
  | _ => 1

def Declaration.count (decl : Declaration) : Bool :=
  match decl.page with
  | .cursor _ _ count => count
  | _ => false

/-- The v0.10 single join (schema-native views). -/
def Declaration.join (decl : Declaration) : Option Join := decl.joins[0]?

/-- Does the declaration use only v0.10 clauses (one join, plain fields, a cursor page)? -/
def Declaration.v1Error? (decl : Declaration) : Option (Syntax × String) :=
  if decl.joins.size > 1 then some (decl.joins[1]!.alias, "more than one join")
  else if let some field := decl.fields.find? (·.rename.isSome) then some (field.source, "field renames")
  else if let some (id, _) := decl.derived[0]? then some (id, "derived")
  else if let some (id, _) := decl.wheres[0]? then some (id, "where")
  else if let some principal := decl.principal then some (principal, "principal")
  else if !decl.isCursor then some (decl.name, ".byId/.byKey pages")
  else if decl.count then some (decl.name, "count := true")
  else if decl.prune then some (decl.name, "prune")
  else none

private def uniqueNames (idents : Array Ident) (what : String := "field") : CommandElabM Unit := do
  let mut seen : NameSet := {}
  for id in idents do
    unless id.getId.isAtomic do throwErrorAt id "view%: expected an unqualified {what} name"
    if seen.contains id.getId then throwErrorAt id "view%: duplicate {what} {id.getId}"
    seen := seen.insert id.getId

private def boolOption (what : String) : Option Term → CommandElabM Bool
  | none => pure false
  | some term => match term with
    | `(false) => pure false
    | `(true) => pure true
    | _ => throwErrorAt term "view%: {what} expects true or false"

def parse (stx : Syntax) : CommandElabM Declaration := do
  let `($[$doc:docComment]? view% $name:ident from $owner:ident where
    $[join := [$joinBefore:viewJoinArg,*]]?
    fields := [$fields:viewFieldArg,*]
    $[join := [$joinAfter:viewJoinArg,*]]?
    $[derived := [$derived:viewDerivedArg,*]]?
    $[where := [$wheres:viewWhereArg,*]]?
    $[principal := $principal:ident]?
    $[filterBy := [$filters:viewFilterArg,*]]?
    $[orderBy := [$orders:ident,*]]?
    $[defaultOrder := .$dir:ident .$defaultOrder:ident]?
    page := $page:viewPage
    $[requireIndex := $requireIndex]?
    $[prune := $prune]?) := stx | throwUnsupportedSyntax
  if joinBefore.isSome && joinAfter.isSome then
    throwErrorAt name "view%: declare the joins in one `join := [...]` clause"
  let joinArgs := ((joinBefore <|> joinAfter).map (·.getElems)).getD #[]
  let joins ← joinArgs.mapM fun join => do
    let `(viewJoinArg| $alias:ident : $target:ident on $key:ident) := join | throwUnsupportedSyntax
    uniqueNames #[alias] (what := "join alias")
    uniqueNames #[key]
    return { alias, target := ← liftCoreM (realizeGlobalConstNoOverload target), key : Join }
  uniqueNames (joins.map (·.alias)) (what := "join alias")
  let owner ← liftCoreM (realizeGlobalConstNoOverload owner)
  let fields ← fields.getElems.mapM fun field => do
    match field with
    | `(viewFieldArg| $rename:ident := $source:ident) =>
      uniqueNames #[rename]
      pure { rename := some rename, source : FieldDecl }
    | `(viewFieldArg| $source:ident) => pure { rename := none, source : FieldDecl }
    | _ => throwUnsupportedSyntax
  if fields.isEmpty then throwErrorAt name "view%: fields must be nonempty"
  let derived ← ((derived.map (·.getElems)).getD #[]).mapM fun arg => do
    let `(viewDerivedArg| $id:ident := $term:term) := arg | throwUnsupportedSyntax
    pure (id, term)
  uniqueNames (derived.map Prod.fst)
  let wheres ← ((wheres.map (·.getElems)).getD #[]).mapM fun arg => do
    let `(viewWhereArg| $id:ident == $term:term) := arg | throwUnsupportedSyntax
    pure (id, term)
  uniqueNames (wheres.map Prod.fst)
  if let some principal := principal then uniqueNames #[principal]
  let filters ← (filters.map (·.getElems) |>.getD #[]).mapM fun filter => do
    let `(viewFilterArg| $id:ident : $ty:term) := filter | throwUnsupportedSyntax
    return (id, ty)
  let orders := (orders.map (·.getElems)).getD #[]
  uniqueNames (filters.map Prod.fst)
  uniqueNames orders
  for (id, _) in filters do
    if [`order, `dir, `limit, `cursor].contains id.getId then
      throwErrorAt id "view%: filter name is reserved by Params"
    if principal.any (·.getId == id.getId) then
      throwErrorAt id "view%: the principal column is bound from the actor, not a filter"
  let pageKind ← match page with
    | `(viewPage| .cursor (defaultLimit := $d:num, maxLimit := $m:num $[, count := $c:ident]?)) => do
      let count ← match c with
        | none => pure false
        | some c => match c.getId with
          | `true => pure true
          | `false => pure false
          | _ => throwErrorAt c "view%: count expects true or false"
      pure (PageKind.cursor d.getNat m.getNat count)
    | `(viewPage| .byId) => pure .byId
    | `(viewPage| .byKey $c:ident) => pure (.byKey c)
    | _ => throwErrorAt page "view%: expected .cursor (…), .byId or .byKey constraint"
  let requireIndex ← boolOption "requireIndex" requireIndex
  let prune ← boolOption "prune" prune
  let (defaultDir, defaultOrder) ← match pageKind with
    | .cursor defaultLimit maxLimit _ => do
      if orders.isEmpty then throwErrorAt name "view%: a .cursor page needs orderBy := [...]"
      let (some dir, some defaultOrder) := (dir, defaultOrder)
        | throwErrorAt name "view%: a .cursor page needs defaultOrder := .asc .field"
      unless orders.any (·.getId == defaultOrder.getId) do
        throwErrorAt defaultOrder "view%: default order must be in orderBy"
      unless [`asc, `desc].contains dir.getId do
        throwErrorAt dir "view%: expected .asc or .desc"
      unless 0 < defaultLimit && defaultLimit ≤ maxLimit && maxLimit ≤ LeanDb.Model.maxPageLimit do
        throwErrorAt name "view%: expected 0 < defaultLimit ≤ maxLimit ≤ {LeanDb.Model.maxPageLimit}"
      pure (dir, defaultOrder)
    | _ => do
      if let some (id, _) := filters[0]? then
        throwErrorAt id "view%: filterBy is rejected for .byId/.byKey pages"
      if let some (id : Ident) := orders[0]? then
        throwErrorAt id "view%: orderBy is rejected for .byId/.byKey pages"
      if let some id := defaultOrder then
        throwErrorAt id "view%: defaultOrder is rejected for .byId/.byKey pages"
      pure (mkIdent `asc, mkIdent `id)
  let doc ← doc.mapM fun doc => liftCoreM (getDocStringText doc)
  return { doc, name, owner, joins, fields, derived, wheres, principal, filters, orders, defaultDir,
           defaultOrder, page := pageKind, requireIndex, prune }

def hasModelEntity (owner : Name) : CommandElabM Bool := liftTermElabM do
  return (← synthInstance? (mkApp (mkConst ``LeanDb.Model.Entity) (mkConst owner))).isSome

def checkWire (id : Ident) (ty : Expr) : TermElabM Unit := do
  unless (← synthInstance? (mkApp (mkConst ``Ontology.Wire) ty)).isSome do
    throwErrorAt id "view%: field {id.getId} requires a Wire instance for {ty}"

private def declaredType (owner : Name) (id : Ident) : CommandElabM Expr := do
  unless (getStructureFields (← getEnv) owner).contains id.getId do
    throwErrorAt id "view%: {owner} has no declared field {id.getId}"
  liftTermElabM do
    forallTelescopeReducing (← getConstInfo (owner ++ id.getId)).type fun _ ty => pure ty

structure Filter where
  name : Name
  ty : String
  /-- The type a present value has (`ty`, or its `Option` payload). -/
  valueTy : String
  optional : Bool
  /-- A present optional parameter may itself be lifted to a nullable column. -/
  wrap : Bool

def resolveFilter (id : Ident) (stx : Term) (columnType : Expr) : CommandElabM Filter := liftTermElabM do
  let ty ← Term.elabType stx
  Term.synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  let normalized ← whnf ty
  let optional := normalized.isAppOfArity ``Option 1
  let input := if optional then normalized.appArg! else ty
  let wrap ← if optional && (← isDefEq ty columnType) then pure true else do
    unless ← isDefEq input columnType do
      throwErrorAt stx "view%: filter {id.getId} must have column type {columnType} or an optional parameter over it"
    pure false
  return ⟨id.getId, ← sourceOf ty, ← sourceOf input, optional, wrap⟩

/-- Every optional filter can be absent. Equality columns (the static `where` and principal
    columns, and the present filters) may occupy the leading index slots in any order,
    followed by the requested order column if it is not already fixed by equality. -/
def checkIndexes (decl : Declaration) (filters : Array Filter)
    (physical : Name → String) (indexes : Array (Array String)) (fixed : Array Name := #[]) :
    CommandElabM Unit := do
  let seed := (fixed.map physical).toList.reverse
  let branches := filters.foldl (init := [seed]) fun branches filter =>
    let present := branches.map (physical filter.name :: ·)
    if filter.optional then branches ++ present else present
  let mut missing : Array String := #[]
  for equality in branches do
    let equality := equality.eraseDups
    for order in decl.orders do
      let order := physical order.getId
      let needOrder := !equality.contains order
      let prefixSize := equality.length + (if needOrder then 1 else 0)
      let supported := indexes.any fun index =>
        index.size ≥ prefixSize &&
          equality.all (fun col => (index.extract 0 equality.length).contains col) &&
          (!needOrder || index[equality.length]? == some order)
      if !supported then
        let needed := equality.reverse ++ (if needOrder then [order] else [])
        missing := missing.push ("(" ++ String.intercalate ", " needed ++ ")")
  unless missing.isEmpty do
    let msg := m!"view%: missing index prefixes for {decl.owner}: {String.intercalate ", " missing.toList}"
    if decl.requireIndex then throwErrorAt decl.name msg else logWarningAt decl.name msg

/-! ## v0.10 helpers (schema-native views: one join, plain fields) -/

structure ProjectedField where
  name : Name
  owner : Name
  column : Ident
  joined : Bool
  ty : String
  optional : Bool

/-- Qualified fields become `alias_field` members on the flat projected row. -/
def resolveFields (decl : Declaration) (columnType : Name → Ident → CommandElabM Expr)
    (idType : Name → String) : CommandElabM (Array ProjectedField) := do
  let mut fields := #[]
  let mut names : NameSet := {}
  for field in decl.fields do
    let id := field.source
    let (name, owner, column, joined) ←
      if id.getId.isAtomic then pure (id.getId, decl.owner, id, false)
      else do
        let some join := decl.join
          | throwErrorAt id "view%: a qualified projection field requires a declared join"
        unless id.getId.getPrefix == join.alias.getId do
          throwErrorAt id "view%: expected a field qualified by the join alias {join.alias.getId}"
        let column := Name.mkSimple id.getId.getString!
        let name := Name.mkSimple (join.alias.getId.getString! ++ "_" ++ column.getString!)
        pure (name, join.target, mkIdentFrom id column, true)
    if names.contains name then throwErrorAt id "view%: duplicate projected field {name}"
    names := names.insert name
    let (ty, optional) ← if column.getId == `id then pure (idType owner, false) else do
      let ty ← columnType owner column
      liftTermElabM do return (← sourceOf ty, (← whnf ty).isAppOfArity ``Option 1)
    fields := fields.push { name, owner, column, joined, ty, optional }
  if decl.join.isSome && !(fields.any (·.joined)) then
    throwErrorAt decl.name "view%: select at least one field from the joined entity"
  return fields

def ProjectedField.rowType (field : ProjectedField) (nullable : Bool) : String :=
  if nullable && field.joined && !field.optional then s!"Option ({field.ty})" else field.ty

structure Projectors where
  source : String
  target : String
  targetType : String

def buildProjectors (decl : Declaration) (row : String) (fields : Array ProjectedField) (nullable : Bool)
    (pureCode : Name → String → String) (columnCode : ProjectedField → String) : Projectors := Id.run do
  let applyFields := fun start (selected : Array ProjectedField) =>
    selected.foldl (fun code field => s!"({code}).apply ({columnCode field})") start
  let some join := decl.join
    | return ⟨applyFields (pureCode decl.owner (row ++ ".mk")) fields, "", ""⟩
  let mut sourceFields := #[]
  let mut targetFields := #[]
  let mut sourceNames := #[]
  let mut targetNames := #[]
  let mut args := #[]
  let mut nextTarget := if nullable then "target" else "joined"
  for h : i in [:fields.size] do
    let field := fields[i]
    let name := s!"v{i}"
    if field.joined then
      targetFields := targetFields.push field
      targetNames := targetNames.push name
      let value := nextTarget ++ ".1"
      let arg := if nullable then
        let op := if field.optional then "bind" else "map"
        s!"(joined.{op} (fun target => {value}))"
        else value
      args := args.push arg
      nextTarget := nextTarget ++ ".2"
    else
      sourceFields := sourceFields.push field
      sourceNames := sourceNames.push name
      args := args.push name
  let targetType := targetFields.foldr (fun field rest => s!"({field.ty}) × ({rest})") "Unit"
  let packed := targetNames.foldr (fun name rest => s!"({name}, {rest})") "()"
  let makeTarget := s!"(fun {String.intercalate " " targetNames.toList} => {packed})"
  let joinedType := if nullable then s!"Option ({targetType})" else targetType
  let makeSource := s!"(fun {String.intercalate " " sourceNames.toList} (joined : {joinedType}) => " ++
    s!"{row}.mk {String.intercalate " " args.toList})"
  return ⟨applyFields (pureCode decl.owner makeSource) sourceFields,
    applyFields (pureCode join.target makeTarget) targetFields, targetType⟩

/-- Does every type (re-elaborated from its printed source, with the view's scoped instances)
    have an instance of `cls`? Generated records derive `BEq`/`Repr` only when they can. -/
def allHave (cls : Name) (types : Array String) : CommandElabM Bool := do
  let env ← getEnv
  try
    activateScoped `LeanDb.Model.View
    liftTermElabM do
      for source in types do
        let .ok stx := Parser.runParserCategory (← getEnv) `term source | return false
        let ty ← Term.elabType stx
        Term.synthesizeSyntheticMVarsNoPostponing
        unless (← synthInstance? (← mkAppM cls #[← instantiateMVars ty])).isSome do return false
      return true
  catch _ => return false
  finally setEnv env

/-- `deriving LeanDb.Model.Domain[, BEq][, Repr]` for a generated record over `types`. -/
def derivingClause (types : Array String) : CommandElabM String := do
  let beq := if ← allHave ``BEq types then ", BEq" else ""
  let repr := if ← allHave ``Repr types then ", Repr" else ""
  return "  deriving LeanDb.Model.Domain" ++ beq ++ repr

/-- The row type and, for a `.cursor` page, its order and parameter types. -/
def emitTypes (decl : Declaration) (fields : Array (Name × String)) (filters : Array Filter) :
    CommandElabM String := do
  let row := full ((← getCurrNamespace) ++ decl.name.getId)
  let structureFields := fields.map fun (name, ty) => s!"  {name} : {ty}\n"
  LeanDb.Model.Deriving.runCommand
    (s!"open scoped LeanDb.Model.View in
structure {row} where\n" ++ String.join structureFields.toList ++
      (← derivingClause (fields.map Prod.snd)))
  if let some doc := decl.doc then
    addDocStringCore ((← getCurrNamespace) ++ decl.name.getId) doc
  unless decl.isCursor do return row
  let cases := decl.orders.map fun id => s!"  | {id.getId}\n"
  LeanDb.Model.Deriving.runCommand
    (s!"inductive {row}.OrderField where\n" ++ String.join cases.toList ++
      "  deriving LeanDb.Model.Domain, BEq, DecidableEq, Repr")
  let params := filters.map fun filter =>
    s!"  {filter.name} : {filter.ty}" ++ (if filter.optional then " := none\n" else "\n")
  LeanDb.Model.Deriving.runCommand
    (s!"open scoped LeanDb.Model.View in
structure {row}.Params where\n" ++ String.join params.toList ++
      s!"  order : {row}.OrderField := .{decl.defaultOrder.getId}\n" ++
      s!"  dir : LeanDb.Model.OrderDir := .{decl.defaultDir.getId}\n" ++
      s!"  limit : Nat := {decl.defaultLimit}\n" ++
      "  cursor : Option LeanDb.Model.PageCursor := none\n" ++
      (← derivingClause (filters.map (·.ty))))
  return row

/-! ## Model views -/

private def modelPath (owner field : Name) : String :=
  full (owner ++ field.appendAfter "Path")

/-- A column of a model entity: a declared field with a generated query column path, a `Wire`
    codec (unless `wire := false`, the principal), and scalar query evidence when `scalar`. -/
private def modelColumnType (owner : Name) (id : Ident) (scalar : Bool) (wire : Bool := true) :
    CommandElabM Expr := do
  let ty ← declaredType owner id
  liftTermElabM do
    if wire then checkWire id ty
    let path := owner ++ id.getId.appendAfter "Path"
    unless (← getEnv).contains path do
      throwErrorAt id "view%: {owner}.{id.getId} has no declared column path"
    unless (← synthInstance? (← mkAppM ``LeanDb.Model.DeclaredQueryColumn #[mkConst path])).isSome do
      throwErrorAt id "view%: {owner}.{id.getId} is not a declared query column"
    if scalar then
      unless (← synthInstance? (mkApp (mkConst ``LeanDb.Model.SqlScalar) ty)).isSome do
        throwErrorAt id "view%: field {id.getId} requires scalar query evidence"
  return ty

/-- A resolved join leg. -/
private structure Leg where
  join : Join
  nullable : Bool
  /-- `Option (Ref U)` or `Ref U`, the key column's type. -/
  keyTy : String
  deriving Inhabited

/-- A projected row field: from a base column (or the row id), or from a join leg. -/
private structure RowField where
  name : Name
  ref : Syntax
  /-- `none`: the base entity; `some i`: join leg `i`. -/
  leg : Option Nat
  column : Name
  /-- The declared column type (`Ref U` for an identity). -/
  ty : String
  optional : Bool
  /-- The type on the row (joined fields of a LEFT JOIN wrapped in `Option`). -/
  rowTy : String
  deriving Inhabited

/-- A base column the projection reads. -/
private structure BaseInput where
  column : Name
  ty : String
  deriving Inhabited

/-- Constants of the standard library are compiled by every target (LeanJS included). -/
private def coreConstant (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    [`Init, `Std, `Lean].any (·.isPrefixOf m)
  | none => false

/-- A derived term runs after the fetch on every backend, including LeanJS: it may not reach
    `IO`, a `partial`/opaque definition, `@[implemented_by]` or `@[extern]` outside the
    standard library. -/
private partial def checkPortable (ref : Syntax) (field : Name) (root : Name) : CommandElabM Unit := do
  let env ← getEnv
  let effects : List Name := [``IO, ``EIO, ``BaseIO, ``IO.RealWorld, ``ST]
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  while !stack.isEmpty do
    let c := stack.head!
    stack := stack.tail!
    if visited.contains c then continue
    visited := visited.insert c
    if effects.contains c then
      throwErrorAt ref "view%: derived {field} is not LeanJS-portable: it uses {c}"
    if coreConstant env c then continue
    if isExtern env c then
      throwErrorAt ref "view%: derived {field} is not LeanJS-portable: {c} is @[extern]"
    if (Compiler.getImplementedBy? env c).isSome then
      throwErrorAt ref "view%: derived {field} is not LeanJS-portable: {c} is @[implemented_by] (or partial)"
    let some info := env.find? c | continue
    if info.isUnsafe then
      throwErrorAt ref "view%: derived {field} is not LeanJS-portable: {c} is unsafe"
    match info with
    | .opaqueInfo _ => throwErrorAt ref "view%: derived {field} is not LeanJS-portable: {c} is partial or opaque"
    | .axiomInfo _ => continue
    | _ => pure ()
    let mut used := info.type.getUsedConstants
    if let some value := info.value? then used := used ++ value.getUsedConstants
    stack := used.toList ++ stack

/-- Atomic identifiers (or the root of a dotted one) occurring in a term. -/
private partial def termIdents (stx : Syntax) : Array Name :=
  match stx with
  | .ident _ _ name _ =>
    let name := name.eraseMacroScopes
    if name.isAtomic then #[name] else #[name.getRoot]
  | .node _ _ args => args.foldl (fun acc arg => acc ++ termIdents arg) #[]
  | _ => #[]

private def parseTerm (source : String) : CommandElabM Term := do
  match Parser.runParserCategory (← getEnv) `term source with
  | .ok stx => pure ⟨stx⟩
  | .error message => throwError "view%: internal type syntax {source}: {message}"

private def rootIdent (name : Name) : Ident := mkIdent (`_root_ ++ name)

/-- A tuple of the leg's selected target fields, `(f₁, (f₂, ()))`, and its type. -/
private def tupleType (types : Array String) : String :=
  types.foldr (fun ty rest => s!"({ty}) × ({rest})") "Unit"

private def tupleAccess (value : String) (index : Nat) : String :=
  (List.replicate index ".2").foldl (· ++ ·) value ++ ".1"

def emitModel (decl : Declaration) (indexes : Array (Array String)) : CommandElabM Unit := do
  let owner := decl.owner
  let ownerTy := full owner
  let row := full ((← getCurrNamespace) ++ decl.name.getId)
  let rowName := (← getCurrNamespace) ++ decl.name.getId
  let principal := decl.principal.map (·.getId)
  let baseFields := getStructureFields (← getEnv) owner
  -- Join legs: a declared reference of the base entity to a model entity.
  let mut legs : Array Leg := #[]
  for join in decl.joins do
    unless ← hasModelEntity join.target do
      throwErrorAt join.alias "view%: joined type {join.target} is not a model entity"
    if principal == some join.key.getId then
      throwErrorAt join.key "view%: the principal column cannot be a join key"
    let ty ← modelColumnType owner join.key false
    let nullable ← liftTermElabM do
      let ref := mkApp (mkConst ``Ontology.EntityId [.zero]) (mkConst join.target)
      if ← isDefEq ty ref then return false
      if ← isDefEq ty (mkApp (mkConst ``Option [.zero]) ref) then return true
      throwErrorAt join.key "view%: expected a reference to {join.target}"
    legs := legs.push { join, nullable, keyTy := ← liftTermElabM (sourceOf ty) }
  -- Projected fields.
  let mut fields : Array RowField := #[]
  let mut names : NameSet := {}
  for field in decl.fields do
    let id := field.source
    let (leg, column, target) ←
      if id.getId.isAtomic then pure (none, id.getId, owner)
      else do
        let some i := legs.findIdx? (·.join.alias.getId == id.getId.getPrefix)
          | if decl.joins.isEmpty then
              throwErrorAt id "view%: a qualified projection field requires a declared join"
            else throwErrorAt id "view%: {id.getId.getPrefix} is not a declared join alias"
        pure (some i, Name.mkSimple id.getId.getString!, legs[i]!.join.target)
    let name := match field.rename, leg with
      | some rename, _ => rename.getId
      | none, none => column
      | none, some i => Name.mkSimple (legs[i]!.join.alias.getId.getString! ++ "_" ++ column.getString!)
    if names.contains name then throwErrorAt (field.rename.getD id) "view%: duplicate projected field {name}"
    names := names.insert name
    if leg.isNone && principal == some column then
      throwErrorAt id "view%: the principal column {column} is never projected"
    let (ty, optional) ← if column == `id then pure (s!"Ontology.Ref {full target}", false) else do
      let ty ← modelColumnType target (mkIdentFrom id column) false
      liftTermElabM do return (← sourceOf ty, (← whnf ty).isAppOfArity ``Option 1)
    let nullable := (leg.map fun i => legs[i]!.nullable).getD false
    let rowTy := if nullable && !optional then s!"Option ({ty})" else ty
    fields := fields.push { name, ref := id, leg, column, ty, optional, rowTy }
  for h : i in [:legs.size] do
    unless fields.any (·.leg == some i) do
      throwErrorAt legs[i].join.alias "view%: select at least one field from the joined entity {legs[i].join.alias.getId}"
  -- Derived fields: the term over its inputs, as an ordinary definition `X.Derive.<name>`.
  let mut derived : Array (Name × Name × Array (Name × Option Nat) × String) := #[]
  let mut derivedBase : Array Name := #[]
  for (id, term) in decl.derived do
    if names.contains id.getId then throwErrorAt id "view%: duplicate projected field {id.getId}"
    let mut inputs : Array (Name × Option Nat) := #[]
    let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
    for candidate in (termIdents term).toList.eraseDups do
      if let some i := fields.findIdx? (·.name == candidate) then
        inputs := inputs.push (candidate, some i)
        binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent candidate) : $(← parseTerm fields[i]!.rowTy))))
      else if baseFields.contains candidate then
        let ty ← modelColumnType owner (mkIdentFrom id candidate) false
        inputs := inputs.push (candidate, none)
        derivedBase := derivedBase.push candidate
        binders := binders.push (← `(Lean.Parser.Term.bracketedBinderF| ($(mkIdent candidate) : $(← parseTerm (← liftTermElabM (sourceOf ty))))))
    let defName := rowName ++ `Derive ++ id.getId
    withRef id <| elabCommand (← `(command| def $(rootIdent defName):ident $binders* := $term))
    checkPortable id id.getId defName
    let resultTy ← liftTermElabM do
      forallTelescopeReducing (← getConstInfo defName).type fun args result => do
        if result.hasAnyFVar (fun fvar => args.contains (.fvar fvar)) then
          throwErrorAt id "view%: derived {id.getId} has a dependent type"
        checkWire id result
        sourceOf result
    derived := derived.push (id.getId, defName, inputs, resultTy)
    names := names.insert id.getId
  -- Static `where` equalities, each an ordinary closed definition `X.Where.<column>`.
  let mut wheres : Array (Name × Name) := #[]
  for (id, term) in decl.wheres do
    if principal == some id.getId then
      throwErrorAt id "view%: the principal column is bound from the actor, not a where clause"
    let ty ← modelColumnType owner id true
    let defName := rowName ++ `Where ++ id.getId
    let tyStx ← parseTerm (← liftTermElabM (sourceOf ty))
    withRef id <| elabCommand (← `(command| def $(rootIdent defName):ident : $tyStx := $term))
    wheres := wheres.push (id.getId, defName)
  -- The principal: filtered on, never projected; scalar evidence but deliberately no `Wire`.
  let principalTy ← decl.principal.mapM fun id => do
    let ty ← modelColumnType owner id true (wire := false)
    liftTermElabM (sourceOf ty)
  let filters ← decl.filters.mapM fun (id, ty) => do
    resolveFilter id ty (← modelColumnType owner id true)
  for id in decl.orders do discard <| modelColumnType owner id true
  -- `.byKey c`: the declared unique constraint's fields are the key.
  let keyFields ← match decl.page with
    | .byKey c => do
      let some entry := (constraintDeclarations.getState (← getEnv)).find?
          (fun entry => entry.owner == owner && entry.name == c.getId)
        | if (indexDeclarations.getState (← getEnv)).any (fun entry => entry.owner == owner && entry.name == c.getId) then
            throwErrorAt c "view%: {owner}.{c.getId} is a non-unique index; .byKey needs a unique constraint (`constraint {owner}.{c.getId} : unique …`)"
          else
            throwErrorAt c "view%: {owner} has no unique constraint {c.getId} (declare `constraint {owner}.{c.getId} : unique …`)"
      entry.fields.mapM fun field => do
        if principal == some field then
          throwErrorAt c "view%: the principal column cannot be a .byKey input"
        let ty ← modelColumnType owner (mkIdentFrom c field) true
        return (field, ← liftTermElabM (sourceOf ty))
    | _ => pure #[]
  if decl.isCursor then
    let fixed := wheres.map Prod.fst ++ principal.toArray
    checkIndexes decl filters (·.toString) indexes fixed
  -- Liveness: a LEFT JOIN whose only projected column is the target identity is the key
  -- column itself (references are checked on every write), so `prune := true` drops it.
  let dropped : Array Bool := legs.mapIdx fun i leg =>
    decl.prune && leg.nullable && fields.all (fun f => f.leg != some i || f.column == `id)
  -- Base columns the projection reads, each once: projected, derived inputs, pruned legs'
  -- keys, then (without `prune`) the rest of the read set.
  let mut base : Array BaseInput := #[]
  let addBase := fun (base : Array BaseInput) (column : Name) (ty : String) =>
    if base.any (·.column == column) then base else base.push { column, ty }
  for field in fields do
    if field.leg.isNone then base := addBase base field.column field.ty
  for column in derivedBase do
    let ty ← modelColumnType owner (mkIdent column) false
    base := addBase base column (← liftTermElabM (sourceOf ty))
  for h : i in [:legs.size] do
    if dropped[i]! then base := addBase base legs[i].join.key.getId legs[i].keyTy
  unless decl.prune do
    let mut extra : Array Name := wheres.map Prod.fst ++ filters.map (·.name) ++
      decl.orders.map (·.getId) ++ legs.map (·.join.key.getId)
    if let .byKey _ := decl.page then extra := extra ++ keyFields.map Prod.fst
    for column in extra do
      if principal == some column then continue
      let ty ← modelColumnType owner (mkIdent column) false
      base := addBase base column (← liftTermElabM (sourceOf ty))
  -- The row type.
  let rowFields := fields.map (fun f => (f.name, f.rowTy)) ++ derived.map fun (name, _, _, ty) => (name, ty)
  discard <| emitTypes decl rowFields filters
  -- Leg projections and values.
  let keptLegs := (List.range legs.size).filter (!dropped[·]!)
  let legFields := fun (i : Nat) => fields.filter (·.leg == some i)
  let legType := fun (i : Nat) =>
    let tuple := tupleType ((legFields i).map (·.ty))
    if legs[i]!.nullable then s!"Option ({tuple})" else tuple
  let columnCode := fun (target : Name) (column : Name) =>
    if column == `id then "LeanDb.Model.ViewProjection.id"
    else s!"LeanDb.Model.ViewProjection.field {modelPath target column}"
  let fieldValue := fun (field : RowField) => Id.run do
    let some i := field.leg | return s!"b{(base.findIdx? (·.column == field.column)).getD 0}"
    if dropped[i]! then return s!"b{(base.findIdx? (·.column == legs[i]!.join.key.getId)).getD 0}"
    let position := ((legFields i).findIdx? (·.name == field.name)).getD 0
    if legs[i]!.nullable then
      let op := if field.optional then "bind" else "map"
      return s!"(j{i}.{op} (fun target => {tupleAccess "target" position}))"
    return tupleAccess s!"j{i}" position
  let derivedValue := fun (defName : Name) (inputs : Array (Name × Option Nat)) =>
    let args := inputs.map fun (column, field) => match field with
      | some i => s!"f{i}"
      | none => s!"b{(base.findIdx? (·.column == column)).getD 0}"
    s!"({full defName} {String.intercalate " " args.toList})"
  let baseBinders := (base.mapIdx fun i input => s!"(b{i} : {input.ty})").toList
  let legBinders := keptLegs.map fun i => s!"(j{i} : {legType i})"
  let lets := (fields.mapIdx fun i field => s!"let f{i} := {fieldValue field}; ").toList
  let rowArgs := (fields.mapIdx fun i _ => s!"f{i}").toList ++
    (derived.map fun (_, defName, inputs, _) => derivedValue defName inputs).toList
  let constructor := s!"(fun {String.intercalate " " (baseBinders ++ legBinders)} => " ++
    String.join lets ++ s!"{row}.mk {String.intercalate " " rowArgs})"
  let projection := base.foldl (fun code input => s!"({code}).apply ({columnCode owner input.column})")
    s!"(LeanDb.Model.ViewProjection.pure (T := {ownerTy}) {constructor})"
  let joinCode := keptLegs.foldr (fun i rest =>
    let leg := legs[i]!
    let selected := legFields i
    let names := (selected.mapIdx fun k _ => s!"t{k}").toList
    let make := s!"(fun {String.intercalate " " ((selected.mapIdx fun k f => s!"(t{k} : {f.ty})").toList)} => " ++
      names.foldr (fun name rest => s!"({name}, {rest})") "()" ++ ")"
    let target := selected.foldl (fun code f => s!"({code}).apply ({columnCode leg.join.target f.column})")
      s!"(LeanDb.Model.ViewProjection.pure (T := {full leg.join.target}) {make})"
    let kind := if leg.nullable then ".optional" else ".required"
    s!"(LeanDb.Model.ViewJoins.on (U := {full leg.join.target}) {modelPath owner leg.join.key.getId} {kind} ({target}) {rest})")
    "LeanDb.Model.ViewJoins.done"
  let joinsArg := if keptLegs.isEmpty then "" else s!" (joins := {joinCode})"
  let storage := s!"(LeanDb.Model.HasEntityResource.witness (family := LeanDb.Model.portableStorage) (T := {ownerTy}))"
  let filterTy := s!"LeanDb.Model.ColFilter LeanDb.Model.portableStorage {storage}"
  let staticFilters := (wheres.map fun (column, defName) =>
      s!"LeanDb.Model.ColFilter.on {modelPath owner column} (.eq {full defName})").toList ++
    (decl.principal.map fun id => s!"LeanDb.Model.ColFilter.principal {modelPath owner id.getId} principal").toList
  let ownerBinder := match decl.principal, principalTy with
    | some _, some ty => s!"(principal : {ty}) "
    | _, _ => ""
  let ownerArg := if decl.principal.isSome then "principal " else ""
  match decl.page with
  | .cursor _ maxLimit count =>
    -- `X.Filter`: one equality refinement per declared filter.
    let filterCases := filters.map fun filter => s!"  | {filter.name} (value : {filter.valueTy})\n"
    LeanDb.Model.Deriving.runCommand
      (s!"open scoped LeanDb.Model.View in\ninductive {row}.Filter where\n" ++ String.join filterCases.toList)
    let toFilter := if filters.isEmpty then "fun filter => nomatch filter" else
      "fun\n" ++ String.join (filters.map fun filter =>
        let value := if filter.wrap then "(some value)" else "value"
        s!"    | .{filter.name} value => LeanDb.Model.ColFilter.on {modelPath owner filter.name} (.eq {value})\n").toList
    LeanDb.Model.Deriving.runCommand
      (s!"def {row}.Filter.toColFilter : {row}.Filter → {filterTy} :=\n  {toFilter}")
    let planOwner := match principalTy with
      | some ty => s!"  principal : {ty}\n"
      | none => ""
    LeanDb.Model.Deriving.runCommand
      (s!"structure {row}.Plan where\n" ++ planOwner ++ s!"  params : {row}.Params\n" ++
        s!"  refinements : List {row}.Filter := []")
    LeanDb.Model.Deriving.runCommand
      (s!"def {row}.plan {ownerBinder}(params : {row}.Params) : {row}.Plan :=\n  " ++
        "{ " ++ (if decl.principal.isSome then "principal, " else "") ++ "params }")
    LeanDb.Model.Deriving.runCommand
      (s!"/-- Refine the plan with one more equality on a declared filter column. -/\n" ++
        s!"def {row}.Plan.«where» (plan : {row}.Plan) (filter : {row}.Filter) : {row}.Plan :=\n  " ++
        "{ plan with refinements := plan.refinements ++ [filter] }")
    LeanDb.Model.Deriving.runCommand
      (s!"/-- Order by a declared order column; resets the cursor. -/\n" ++
        s!"def {row}.Plan.orderBy (plan : {row}.Plan) (order : {row}.OrderField) (dir : LeanDb.Model.OrderDir) : {row}.Plan :=\n  " ++
        "{ plan with params := { plan.params with order, dir, cursor := none } }")
    let paramFilters := filters.map fun filter =>
      let field := modelPath owner filter.name
      if filter.optional then
        let value := if filter.wrap then "(some value)" else "value"
        s!"(params.{filter.name}.map (fun value => LeanDb.Model.ColFilter.on {field} (.eq {value})))"
      else s!"(some (LeanDb.Model.ColFilter.on {field} (.eq params.{filter.name})))"
    let principalBind := if decl.principal.isSome then "  let principal := plan.principal\n" else ""
    LeanDb.Model.Deriving.runCommand
      (s!"def {row}.Plan.filters (plan : {row}.Plan) : List ({filterTy}) :=\n" ++
        "  let params := plan.params\n" ++ principalBind ++
        s!"  [{String.intercalate ", " staticFilters}] ++\n" ++
        s!"    ([{String.intercalate ", " paramFilters.toList}].filterMap id) ++\n" ++
        s!"    plan.refinements.map {row}.Filter.toColFilter")
    let orderCode := decl.orders.map fun id =>
      s!"      | .{id.getId} => LeanDb.Model.OrderSpec.byColumn {modelPath owner id.getId} params.dir\n"
    let page := s!"LeanDb.Model.Query.viewPage ({projection})\n" ++
      "      plan.filters\n" ++
      "      (match params.order with\n" ++ String.join orderCode.toList ++
      s!"      ) (min params.limit {maxLimit}) params.cursor{joinsArg}"
    let body := if count then
        s!"  do\n    let page ← {page}\n" ++
        s!"    let total ← LeanDb.Model.Query.queryCount (T := {ownerTy}) plan.filters\n" ++
        "    return { page with totalCount := some total }"
      else s!"  {page}"
    LeanDb.Model.Deriving.runCommand
      (s!"def {row}.Plan.run (plan : {row}.Plan) : LeanDb.Model.Query (LeanDb.Model.PageResult {row}) :=\n" ++
        "  let params := plan.params\n" ++ body)
    LeanDb.Model.Deriving.runCommand
      (s!"def {row}.query {ownerBinder}(params : {row}.Params) : LeanDb.Model.Query (LeanDb.Model.PageResult {row}) :=\n" ++
        s!"  ({row}.plan {ownerArg}params).run")
    LeanDb.Model.Deriving.runCommand
      (s!"instance : LeanDb.Model.PagedParams {row}.Params {row}.OrderField where\n" ++
        "  order params := params.order\n  dir params := params.dir\n  limit params := params.limit\n" ++
        "  cursor params := params.cursor\n" ++
        "  setOrder params order dir := { params with order, dir, cursor := none }\n" ++
        "  setCursor params cursor := { params with cursor }")
  | .byId =>
    LeanDb.Model.Deriving.runCommand
      (s!"open scoped LeanDb.Model.View in\nstructure {row}.Key where\n  id : Ontology.Ref {ownerTy}\n" ++
        "  deriving LeanDb.Model.Domain, BEq, Repr")

    LeanDb.Model.Deriving.runCommand
      (s!"def {row}.query {ownerBinder}(key : {row}.Key) : LeanDb.Model.Query (Option {row}) :=\n" ++
        s!"  LeanDb.Model.Query.viewOne ({projection})\n    (some key.id) [{String.intercalate ", " staticFilters}]{joinsArg}")
  | .byKey _ =>
    let keyDecls := keyFields.map fun (field, ty) => s!"  {field} : {ty}\n"
    LeanDb.Model.Deriving.runCommand
      (s!"open scoped LeanDb.Model.View in\nstructure {row}.Key where\n" ++ String.join keyDecls.toList ++
        (← derivingClause (keyFields.map Prod.snd)))
    let keyFilters := keyFields.map fun (field, _) =>
      s!"LeanDb.Model.ColFilter.on {modelPath owner field} (.eq key.{field})"
    LeanDb.Model.Deriving.runCommand
      (s!"def {row}.query {ownerBinder}(key : {row}.Key) : LeanDb.Model.Query (Option {row}) :=\n" ++
        s!"  LeanDb.Model.Query.viewOne ({projection})\n    none [{String.intercalate ", " (keyFilters.toList ++ staticFilters)}]{joinsArg}")

/-- The declared index keys of a model entity: every unique constraint and every `index`. -/
def modelIndexes (owner : Name) : CommandElabM (Array (Array String)) := do
  let env ← getEnv
  let keys := fun (entries : Array LeanDb.Model.Deriving.ConstraintEntry) =>
    entries.filterMap fun entry =>
      if entry.owner == owner then some (entry.fields.map (·.toString)) else none
  return keys (constraintDeclarations.getState env) ++ keys (indexDeclarations.getState env)

@[command_elab viewCmd]
def elabModelView : CommandElab := fun stx => do
  let decl ← parse stx
  unless ← hasModelEntity decl.owner do
    throwErrorAt decl.name "view%: {decl.owner} is not a model entity. Import LeanDb.Native for schema% views"
  emitModel decl (← modelIndexes decl.owner)

end LeanDb.ViewElab
