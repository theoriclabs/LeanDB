import TestsModel.Represent
import TestsModel.Post
import TestsModel.Commands
import TestsModel.Revisions
import TestsModel.Wave2Prereqs
import TestsModel.LoansRun
import TestsModel.PostRun
import TestsModel.RepresentRun
import TestsModel.RepresentNative
import TestsModel.JsonColumns
import TestsModel.LibraryRuntime
import TestsModel.GateEvolution
import TestsModel.UniqueSources
import TestsModel.WideSchema
import TestsModel.Defaults
import TestsModel.TableNames
import TestsModel.Concurrency
import TestsModel.Queries
import TestsModel.Views
import TestsModel.ViewsV2

import TestsModel.ScaledQuery
import TestsModel.Versioned

/-! `leandb_model_tests`: `LeanDb.Model` programs on both backends, and the model on SQLite
(`LeanDb.Native`). The model modules check their declarations at compile time
(`#guard_msgs`, `#guard`); this runs the scenarios. -/

def main : IO Unit := do
  -- The same programs in memory and on SQLite.
  LoansRun.run
  PostRun.run
  RepresentRun.run
  TestsModel.Revisions.run
  TestsModel.Wave2Prereqs.run
  -- Model entities on SQLite: migrations, structured columns, represented fields.
  LibraryRuntimeFixture.run
  JsonColumnFixture.run
  RepresentNative.run
  GateEvolutionFixture.run
  UniqueSourcesFixture.run
  -- More than fifteen entities in one schema (#139).
  WideSchemaFixture.run
  ModelTableNames.run
  ModelConcurrency.run
  ModelQueries.run
  TestsModel.Views.run
  TestsModel.ViewsV2.run
  TestsModel.ScaledQuery.run
  VersionedFixture.run
  IO.println "LeanDb.Model tests passed"
