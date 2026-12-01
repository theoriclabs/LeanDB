import LeanDb.Model.ViewElab
import LeanDb.Native.View

/-! Schema-native support for `view%`. It reuses the field symbols and indexes
already declared on the source entity. -/

namespace LeanDb.Native.ViewElab

open Lean Meta Elab Command
open LeanDb.ViewElab
open LeanDb.Model.Deriving (full sourceOf)

private unsafe def evalIndexesUnsafe (e : Expr) : MetaM (Array IndexSpec) :=
  evalExpr (Array IndexSpec) (mkApp (mkConst ``Array [.zero]) (mkConst ``IndexSpec)) e

@[implemented_by evalIndexesUnsafe]
private opaque evalIndexes (e : Expr) : MetaM (Array IndexSpec)

private def indexesOf (owner : Name) : CommandElabM (Array (Array String)) := liftTermElabM do
  let owner := mkConst owner
  let inst ← synthInstance (mkApp (mkConst ``Indexes) owner)
  let indexes ← evalIndexes (mkApp2 (mkConst ``Indexes.indexes) owner inst)
  return indexes.filterMap fun ix =>
    if ix.partialWhere.isNone && ix.collate != some .nocase then some ix.columns else none

private def fieldSymbols (entity : Expr) (owner : Name) : CommandElabM Name := liftTermElabM do
  let .const name _ ← whnf (mkApp2 (mkConst ``Entity.Field) (mkConst owner) entity)
    | throwError "view%: expected generated field symbols for {owner}"
  return name

private def columnType (owner symbols : Name) (id : Ident) (scalar : Bool) :
    CommandElabM Expr := liftTermElabM do
  let symbol := symbols ++ id.getId
  unless (← getEnv).isConstructor symbol do
    throwErrorAt id "view%: {owner}.{id.getId} is not a SQL column"
  let ty ← whnf (← mkAppOptM ``Entity.fieldTy #[some (mkConst owner), none, some (mkConst symbol)])
  checkWire id ty
  if scalar then
    let spec ← mkAppOptM ``Entity.fieldSpec #[some (mkConst owner), none, some (mkConst symbol)]
    let sqlType ← withTransparency .all (whnf (mkApp (mkConst ``ColumnSpec.sqlType) spec))
    let shape ← withTransparency .all (whnf (mkApp (mkConst ``ColumnSpec.shape) spec))
    unless sqlType.isConstOf ``SqlType.integer ||
        (sqlType.isConstOf ``SqlType.text && shape.isAppOfArity ``Option.none 1) do
      throwErrorAt id "view%: field {id.getId} must be an integer or text scalar"
  return ty

private def resolveJoin (owner : Name) (join : LeanDb.ViewElab.Join) :
    CommandElabM (Name × Name × Bool) := do
  let target ← liftTermElabM <| synthInstance? (mkApp (mkConst ``Entity) (mkConst join.target))
  let some target := target
    | throwErrorAt join.alias "view%: joined type {join.target} is not a native entity"
  let key := owner ++ `ForeignKey ++ join.key.getId
  let nullable ← liftTermElabM do
    unless (← getEnv).isConstructor key do
      throwErrorAt join.key "view%: expected a declared schema foreign key"
    let owner := mkConst owner
    let key := mkConst key
    let actual ← mkAppOptM ``ForeignKey.Target #[some owner, none, none, some key]
    unless ← isDefEq actual (mkConst join.target) do
      throwErrorAt join.key "view%: expected a reference to {join.target}"
    let field ← mkAppOptM ``ForeignKey.field #[some owner, none, none, some key]
    let spec ← mkAppOptM ``Entity.fieldSpec #[some owner, none, some field]
    let nullable ← withTransparency .all (whnf (mkApp (mkConst ``ColumnSpec.nullable) spec))
    if nullable.isConstOf ``Bool.true then return true
    if nullable.isConstOf ``Bool.false then return false
    throwErrorAt join.key "view%: expected declared nullability for the schema foreign key"
  return (← fieldSymbols target join.target, key, nullable)

private def emitNative (decl : LeanDb.ViewElab.Declaration) (symbols : Name) (indexes : Array (Array String)) :
    CommandElabM Unit := do
  if let some (ref, what) := decl.v1Error? then
    throwErrorAt ref "view%: {what} requires a model entity (`deriving Entity` with `native_schema%`); {decl.owner} is a schema-native entity"
  let owner := full decl.owner
  let symbol := fun name => full (symbols ++ name)
  let joined ← decl.join.mapM (resolveJoin decl.owner)
  let nullable := (joined.map fun (_, _, nullable) => nullable).getD false
  let symbolsFor := fun type =>
    if type == decl.owner then symbols else (joined.map Prod.fst).getD symbols
  let columns ← resolveFields decl (fun type id => columnType type (symbolsFor type) id false)
    (fun type => s!"LeanDb.Id {full type}")
  let filters ← decl.filters.mapM fun (id, ty) => do
    resolveFilter id ty (← columnType decl.owner symbols id true)
  for id in decl.orders do discard <| columnType decl.owner symbols id true
  let mut physical : NameMap String := {}
  for id in decl.orders ++ (decl.filters.map Prod.fst) do
    let name ← liftTermElabM do
      let spec ← mkAppOptM ``Entity.fieldSpec
        #[some (mkConst decl.owner), none, some (mkConst (symbols ++ id.getId))]
      let .lit (.strVal name) ← withTransparency .all (whnf (mkApp (mkConst ``ColumnSpec.name) spec))
        | throwErrorAt id "view%: expected a declared SQL column name"
      pure name
    physical := physical.insert id.getId name
  checkIndexes decl filters (fun name => (physical.find? name).getD name.toString) indexes
  let row ← emitTypes decl (columns.map fun field => (field.name, field.rowType nullable)) filters
  let projectors := buildProjectors decl row columns nullable
    (fun type code =>
      s!"(LeanDb.ColumnQuery.Projection.pure {code} : LeanDb.ColumnQuery.Projection {full type} _)")
    fun field =>
      if field.column.getId == `id then "LeanDb.ColumnQuery.Projection.id"
      else s!"LeanDb.Native.viewField (T := {full field.owner}) " ++
        full (symbolsFor field.owner ++ field.column.getId)
  let filterCode := filters.map fun filter =>
    let field := symbol filter.name
    if filter.optional then
      let value := if filter.wrap then "(some value)" else "value"
      s!"  let f_{filter.name} ← params.{filter.name}.mapM (fun value => LeanDb.Native.viewFilter (T := {owner}) {field} {value})\n"
    else
      s!"  let f_{filter.name} ← some <$> LeanDb.Native.viewFilter (T := {owner}) {field} params.{filter.name}\n"
  let filterValues := filters.map fun f => s!"f_{f.name}"
  let orderCode := decl.orders.map fun id =>
    s!"    | .{id.getId} => LeanDb.Native.viewWindow (T := {owner}) {symbol id.getId} params.dir limit params.cursor\n"
  let filterList := s!"[{String.intercalate ", " filterValues.toList}].filterMap id"
  let mut schemaHead := "{s : Type}" ++ s!" [LeanDb.IsSchema s] [LeanDb.IsSchema.Has s {owner}]"
  let mut planHead := ""
  let mut planType := s!"LeanDb.Native.ViewPlan {owner} {row}"
  let mut planBody := s!"  return ⟨{projectors.source}, {filterList}, window, limit⟩"
  let mut schemaArg := ""
  if let (some join, some (_, key, _)) := (decl.join, joined) then
    let target := full join.target
    schemaHead := schemaHead ++ s!" [LeanDb.IsSchema.Has s {target}] [LeanDb.IsSchema.HasPack s {owner}]"
    planHead := schemaHead ++ " "
    planType := s!"LeanDb.Native.JoinedViewPlan {owner} {target} ({projectors.targetType}) {row}"
    planBody :=
      s!"  let fk ← LeanDb.ColumnQuery.ForeignJoin.ofKey (T := {owner}) (U := {target}) {full key} rfl {nullable}\n" ++
      s!"  return ⟨⟨fk, {projectors.source}, {projectors.target}, {filterList}, window⟩, limit⟩"
    schemaArg := " (s := s)"
  LeanDb.Model.Deriving.runCommand
    (s!"def {row}.plan {planHead}(params : {row}.Params) : Except String ({planType}) := do\n" ++
      s!"  let limit := min params.limit {decl.maxLimit}\n" ++
      String.join filterCode.toList ++ "  let window ← match params.order with\n" ++
      String.join orderCode.toList ++ planBody)
  LeanDb.Model.Deriving.runCommand
    (s!"def {row}.query {schemaHead}\n" ++
      s!"    (params : {row}.Params) : LeanDb.Read s (Except String (LeanDb.Model.PageResult {row})) :=\n" ++
      s!"  match {row}.plan{schemaArg} params with\n" ++
      "  | .ok plan => plan.read\n  | .error why => pure (.error why)")

@[command_elab LeanDb.ViewElab.viewCmd]
def elabNativeView : CommandElab := fun stx => do
  let decl ← parse stx
  let entity ← liftTermElabM <| synthInstance? (mkApp (mkConst ``Entity) (mkConst decl.owner))
  let some entity := entity | throwUnsupportedSyntax
  let indexes ← indexesOf decl.owner
  if ← hasModelEntity decl.owner then
    emitModel decl (indexes ++ (← modelIndexes decl.owner))
  else
    emitNative decl (← fieldSymbols entity decl.owner) indexes

end LeanDb.Native.ViewElab
