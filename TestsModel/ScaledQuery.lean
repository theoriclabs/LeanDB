import TestsModel.Twin

namespace TestsModel.ScaledQuery

open LeanDb.Model

structure Sample where
  runtime : ScaledInt 3
  deriving Entity

native_schema% SampleSchema := Sample

private def seed (runtimes : List (ScaledInt 3)) : DB Unit := do
  for runtime in runtimes do
    discard <| Sample.insert ⟨runtime⟩

private def ordered : Query (List (String × Int)) := do
  let order := OrderSpec.byColumn Sample.runtimePath .asc
  let first ← Query.queryPage (T := Sample) [] order 2
  let second ← match first.nextCursor with
    | none => pure #[]
    | some cursor => (·.rows) <$> Query.queryPage (T := Sample) [] order 3 (some cursor)
  return ((first.rows ++ second).map fun row => (row.id.key, row.runtime.raw)).toList

private def atLeast (threshold : ScaledInt 3) : Query (List Int) := do
  let values ← Query.queryDistinct (T := Sample) (QueryColumn.of Sample.runtimePath)
    [ColFilter.on Sample.runtimePath (.ge threshold)]
  return (values.map (·.raw)).toList

derive_requirements seed, ordered, atLeast

def run : IO Unit := do
  let values ← [10, -3, 2, 2, 9007199254740993].mapM fun raw =>
    parse (toString raw) (ScaledInt.ofRaw (decimals := 3) raw)
  let threshold ← parse "threshold" (ScaledInt.ofRaw 2)
  let tables := [Table.of SampleSchema Sample]
  scenario SampleSchema "scaled-query" do
    discard <| command tables "seed scaled values" (fun () => "ok") (seed values)
      (seed.withResources seed.Requirements.infer values)
    let rows ← query tables "scaled keyset pages" reprStr ordered
      (ordered.withResources ordered.Requirements.infer)
    check (rows == reprStr ([("2", -3), ("3", 2), ("4", 2), ("1", 10), ("5", 9007199254740993)] :
      List (String × Int))) s!"scaled numeric order or cursor boundary: {rows}"
    let distinct ← query tables "scaled distinct filter" reprStr (atLeast threshold)
      (atLeast.withResources atLeast.Requirements.infer threshold)
    check (distinct == reprStr ([2, 10, 9007199254740993] : List Int))
      s!"scaled numeric filter or distinct: {distinct}"
  IO.println "ScaledInt keyset pagination and distinct filters PASS"

end TestsModel.ScaledQuery
