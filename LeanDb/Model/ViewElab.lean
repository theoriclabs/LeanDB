import LeanDb.Model.Deriving

/-! `view%` declares a wire row, closed ordering choices, typed equality parameters,
and a bounded keyset query.

```lean
view% BenchmarkRow from Benchmark where
  fields := [id, kernel, actualNs]
  filterBy := [gpu : GpuTarget, kind : Option KernelKind]
  orderBy := [actualNs, kernel]
  defaultOrder := .asc .actualNs
  page := .cursor (defaultLimit := 100, maxLimit := 500)
  requireIndex := true
```

An optional filter omits its predicate when absent. Each filter combination
and order must have an index prefix when `requireIndex := true`. The default
is to warn about missing prefixes. A projected row includes only `fields`.

Declare `join := [run : BenchmarkRun on runId]` and project a field such
as `run.label` to expose `run_label`. A required FK uses INNER JOIN.
A nullable FK uses LEFT JOIN and wraps joined fields in `Option`, leaving
already optional fields single-layer. Project the joined ID to distinguish a
missing target from a matched row whose projected field is NULL.
Filters, order, index checks and cursors refer to the base entity.

With `import LeanDb.Model`, `BenchmarkRow.query` is a portable `Query`.
Run `derive_requirements BenchmarkRow.query` to use it with SQL interpreters.
With `import LeanDb.Native`, a schema-native entity also supports `view%`,
generating a typed `Read` and a `BenchmarkRow.plan` consumable by
`LeanDb.Postgres.viewPage`. -/

namespace LeanDb.ViewElab

open Lean Meta Elab Command
open LeanDb.Model.Deriving (full sourceOf constraintDeclarations)

declare_syntax_cat viewJoinArg
syntax ident " : " ident &"on " ident : viewJoinArg

declare_syntax_cat viewFilterArg
syntax ident " : " term : viewFilterArg

syntax (name := viewCmd) "view% " ident &"from " ident " where"
  (ppIndent(ppLine &"join " ":= " "[" viewJoinArg "]"))?
  ppIndent(ppLine &"fields " ":= " "[" ident,* "]")
  (ppIndent(ppLine &"join " ":= " "[" viewJoinArg "]"))?
  (ppIndent(ppLine &"filterBy " ":= " "[" viewFilterArg,* "]"))?
  ppIndent(ppLine &"orderBy " ":= " "[" ident,* "]")
  ppIndent(ppLine &"defaultOrder " ":= " "." ident "." ident)
  ppIndent(ppLine &"page " ":= " "." &"cursor" " (" &"defaultLimit " ":= " num ", " &"maxLimit " ":= " num ")")
  (ppIndent(ppLine &"requireIndex " ":= " term))? : command

structure Join where
  alias : Ident
  target : Name
  key : Ident

structure Declaration where
  name : Ident
  owner : Name
  fields : Array Ident
  join : Option Join
  filters : Array (Ident × Term)
  orders : Array Ident
  defaultDir : Ident
  defaultOrder : Ident
  defaultLimit : Nat
  maxLimit : Nat
  requireIndex : Bool

private def uniqueNames (idents : Array Ident) : CommandElabM Unit := do
  let mut seen : NameSet := {}
  for id in idents do
    unless id.getId.isAtomic do throwErrorAt id "view%: expected an unqualified field name"
    if seen.contains id.getId then throwErrorAt id "view%: duplicate field {id.getId}"
    seen := seen.insert id.getId

def parse (stx : Syntax) : CommandElabM Declaration := do
  let `(view% $name:ident from $owner:ident where
    $[join := [$joinBefore:viewJoinArg]]?
    fields := [$fields:ident,*]
    $[join := [$joinAfter:viewJoinArg]]?
    $[filterBy := [$filters:viewFilterArg,*]]?
    orderBy := [$orders:ident,*]
    defaultOrder := .$dir:ident .$defaultOrder:ident
    page := .cursor (defaultLimit := $defaultLimit:num, maxLimit := $maxLimit:num)
    $[requireIndex := $requireIndex:term]?) := stx | throwUnsupportedSyntax
  if joinBefore.isSome && joinAfter.isSome then
    throwErrorAt name "view%: declare at most one join"
  let join ← (joinBefore <|> joinAfter).mapM fun join => do
    let `(viewJoinArg| $alias:ident : $target:ident on $key:ident) := join | throwUnsupportedSyntax
    uniqueNames #[alias]
    uniqueNames #[key]
    return { alias, target := ← liftCoreM (realizeGlobalConstNoOverload target), key }
  let owner ← liftCoreM (realizeGlobalConstNoOverload owner)
  let filters ← (filters.map (·.getElems) |>.getD #[]).mapM fun filter => do
    let `(viewFilterArg| $id:ident : $ty:term) := filter | throwUnsupportedSyntax
    return (id, ty)
  let fields := fields.getElems
  let orders := orders.getElems
  if fields.isEmpty then throwErrorAt name "view%: fields must be nonempty"
  uniqueNames (filters.map Prod.fst)
  uniqueNames orders
  for (id, _) in filters do
    if [`order, `dir, `limit, `cursor].contains id.getId then
      throwErrorAt id "view%: filter name is reserved by Params"
  unless orders.any (·.getId == defaultOrder.getId) do
    throwErrorAt defaultOrder "view%: default order must be in orderBy"
  unless [`asc, `desc].contains dir.getId do
    throwErrorAt dir "view%: expected .asc or .desc"
  let defaultLimit := defaultLimit.getNat
  let maxLimit := maxLimit.getNat
  unless 0 < defaultLimit && defaultLimit ≤ maxLimit && maxLimit ≤ LeanDb.Model.maxPageLimit do
    throwErrorAt name "view%: expected 0 < defaultLimit ≤ maxLimit ≤ {LeanDb.Model.maxPageLimit}"
  let requireIndex ← match requireIndex with
    | none => pure false
    | some term => match term with
      | `(false) => pure false
      | `(true) => pure true
      | _ => throwErrorAt term "view%: requireIndex expects true or false"
  return { name, owner, fields, join, filters, orders, defaultDir := dir, defaultOrder
           defaultLimit, maxLimit, requireIndex }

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
  return ⟨id.getId, ← sourceOf ty, optional, wrap⟩

/-- Every optional filter can be absent. Equality columns may occupy the leading
    index slots in any order, followed by the requested order column if it is
    not already fixed by equality. -/
def checkIndexes (decl : Declaration) (filters : Array Filter)
    (physical : Name → String) (indexes : Array (Array String)) : CommandElabM Unit := do
  let branches := filters.foldl (init := [[]]) fun branches filter =>
    let present := branches.map (physical filter.name :: ·)
    if filter.optional then branches ++ present else present
  let mut missing : Array String := #[]
  for equality in branches do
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
  for id in decl.fields do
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

def emitTypes (decl : Declaration) (fields : Array (Name × String)) (filters : Array Filter) :
    CommandElabM String := do
  let row := full ((← getCurrNamespace) ++ decl.name.getId)
  let structureFields := fields.map fun (name, ty) => s!"  {name} : {ty}\n"
  LeanDb.Model.Deriving.runCommand
    (s!"open scoped LeanDb.Model.View in
structure {row} where\n" ++ String.join structureFields.toList ++
      "  deriving LeanDb.Model.Domain, BEq, Repr")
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
      "  deriving LeanDb.Model.Domain, BEq, Repr")
  return row

private def modelPath (owner field : Name) : String :=
  full (owner ++ field.appendAfter "Path")

private def modelColumnType (owner : Name) (id : Ident) (scalar : Bool) : CommandElabM Expr := do
  let ty ← declaredType owner id
  liftTermElabM do
    checkWire id ty
    let path := owner ++ id.getId.appendAfter "Path"
    unless (← getEnv).contains path do
      throwErrorAt id "view%: {owner}.{id.getId} has no declared column path"
    unless (← synthInstance? (← mkAppM ``LeanDb.Model.DeclaredQueryColumn #[mkConst path])).isSome do
      throwErrorAt id "view%: {owner}.{id.getId} is not a declared query column"
    if scalar then
      unless (← synthInstance? (mkApp (mkConst ``LeanDb.Model.SqlScalar) ty)).isSome do
        throwErrorAt id "view%: field {id.getId} requires scalar query evidence"
  return ty

def emitModel (decl : Declaration) (indexes : Array (Array String)) : CommandElabM Unit := do
  let nullable ← decl.join.mapM fun join => do
    unless ← hasModelEntity join.target do
      throwErrorAt join.alias "view%: joined type {join.target} is not a model entity"
    let ty ← modelColumnType decl.owner join.key false
    liftTermElabM do
      let ref := mkApp (mkConst ``Ontology.EntityId [.zero]) (mkConst join.target)
      if ← isDefEq ty ref then return false
      if ← isDefEq ty (mkApp (mkConst ``Option [.zero]) ref) then return true
      throwErrorAt join.key "view%: expected a reference to {join.target}"
  let nullable := nullable.getD false
  let columns ← resolveFields decl (fun owner id => modelColumnType owner id false)
    (fun owner => s!"Ontology.Ref {full owner}")
  let filters ← decl.filters.mapM fun (id, ty) => do
    resolveFilter id ty (← modelColumnType decl.owner id true)
  for id in decl.orders do discard <| modelColumnType decl.owner id true
  checkIndexes decl filters (·.toString) indexes
  let row ← emitTypes decl (columns.map fun field => (field.name, field.rowType nullable)) filters
  let projectors := buildProjectors decl row columns nullable
    (fun owner code => s!"(LeanDb.Model.ViewProjection.pure (T := {full owner}) {code})")
    fun field =>
      if field.column.getId == `id then "LeanDb.Model.ViewProjection.id"
      else s!"LeanDb.Model.ViewProjection.field {modelPath field.owner field.column.getId}"
  let queryCode := match decl.join with
    | none => s!"LeanDb.Model.Query.viewPage ({projectors.source})"
    | some join =>
      let op := if nullable then "leftJoinViewPage" else "joinViewPage"
      s!"LeanDb.Model.Query.{op} {modelPath decl.owner join.key.getId} " ++
      s!"({projectors.source}) ({projectors.target})"
  let filterCode := filters.map fun filter =>
    let field := modelPath decl.owner filter.name
    if filter.optional then
      let value := if filter.wrap then "(some value)" else "value"
      s!"(params.{filter.name}.map (fun value => LeanDb.Model.ColFilter.on {field} (.eq {value})))"
    else s!"(some (LeanDb.Model.ColFilter.on {field} (.eq params.{filter.name})))"
  let orderCode := decl.orders.map fun id =>
    s!"    | .{id.getId} => LeanDb.Model.OrderSpec.byColumn {modelPath decl.owner id.getId} params.dir\n"
  LeanDb.Model.Deriving.runCommand
    (s!"def {row}.query (params : {row}.Params) : LeanDb.Model.Query (LeanDb.Model.PageResult {row}) :=\n" ++
      s!"  {queryCode}\n" ++
      s!"    ([{String.intercalate ", " filterCode.toList}].filterMap id)\n" ++
      "    (match params.order with\n" ++ String.join orderCode.toList ++
      s!"    ) (min params.limit {decl.maxLimit}) params.cursor")

def modelIndexes (owner : Name) : CommandElabM (Array (Array String)) := do
  return (constraintDeclarations.getState (← getEnv)).filterMap fun entry =>
    if entry.owner == owner then some (entry.fields.map (·.toString)) else none

@[command_elab viewCmd]
def elabModelView : CommandElab := fun stx => do
  let decl ← parse stx
  unless ← hasModelEntity decl.owner do
    throwErrorAt decl.name "view%: {decl.owner} is not a model entity. Import LeanDb.Native for schema% views"
  emitModel decl (← modelIndexes decl.owner)

end LeanDb.ViewElab
