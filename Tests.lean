import LeanDb
import Std.Http.Test.Helpers
import TestsLdb01
import TestsLdb15
import TestsLdb16
import TestsLdb17
import TestsLdb18
import TestsLdb19
import TestsLdb20
import TestsLdb21
import TestsLdb22
import TestsLdb23
import TestsLdb24
import TestsM14a
import TestsM14b
import TestsM14c
import TestsM15a
import CheckAxioms
import TestsLdb12
import TestsAffinityConformance
import TestsLdb14
import TestsEngine.Fixtures
import TestsEngine.Pure
import TestsEngine.ClosedWorlds
import TestsEngine.Plans
import TestsEngine.TypedPred
import TestsEngine.EndToEnd
import TestsEngine.Migrations
import TestsEngine.Storage
import TestsEngine.Importer
import TestsEngine.JsonShapes
import TestsEngine.EnumSet
import TestsEngine.OptionalFilters
import TestsEngine.Inline
import TestsEngine.ChildTables
import TestsEngine.Sessions
import TestsEngine.Restore
import TestsEngine.Chains
import TestsEngine.Footprints
import TestsEngine.Http
import TestsEngine.Cli
import TestsEngine.StdioHost
import TestsEngine.Scaffold

/-! Engine tests: codecs, deriving, the dependent select against a real
SQLite file, CAS staleness, FK restriction. Fixture types live in
`TestsEngine/Fixtures.lean` and the suites in topic modules under
`TestsEngine/` — the engine library itself imports no domain. This file
is the runner: `main` calls every suite in a fixed order. -/

open LeanDb

def main : IO UInt32 := do
  testCliLimits
  testStrictSchemaJson
  testRowsLimitPushdown
  testFetchFilteredLimitBound
  testCliArgNatBound
  testIntDefaultRender
  testFreezeNames
  testPortOf
  testSeedGuard
  testModuleNameOk
  testStdioLineCap
  testStdioInvalidUtf8
  testStdioShortReads
  testScaffoldReservedModule
  testTomlString
  testHttpBodyLimits
  testHttpGate
  testWalOpen
  testLogPolicy
  testCodecs
  testBaseSpecs
  testNextLineCap
  testSession
  testMcpRpc
  testRestoreSafety
  testRestoreWalSource
  testRestoreResilience
  testHandleBoundary
  testRestoreWriterGuard
  testHostHandshakeDeadline
  testChain
  testStatusRebuildWarning
  testFootprints
  testExtRefAndCrossPkgFootprint
  testDerivedSpec
  testExplicitTableNames
  testSortBy
  testPlans
  testTypedPred
  testQuantifiers
  testHostSpecParsing
  testHostPortWiring
  testProcessLineGuard
  testCoherence
  testClosedEnum
  testDefaults
  testRealLiterals
  testJson
  testEndToEnd
  testNanReal
  testInfReal
  testParamSplitEndToEnd
  testQuantifiersEndToEnd
  testMigrations
  testMissingMigrationSchema
  testMigrationErrorPragmas
  testCustomStepTxGuard
  testSqlQuoting
  testEmptyEntity
  testBlobColumn
  testUniqueConstraint
  testConstraintClassify
  testImportNotCarried
  testQuotedEndToEnd
  testAdoptAffinity
  testForeignFileRefused
  testImportUnusableNames
  testImportHostileDeclType
  testImportHostileNames
  testImportWithoutRowidPhrase
  testImportDualFk
  testImportSurvivalClaims
  Lep3.run
  EnumSetA.run
  testOptionalParamPlans
  testOptionalParamEndToEnd
  InlineC.run
  ChildD.run
  TestsLdb01.run
  TestsLdb15.run
  TestsLdb16.run
  TestsLdb17.run
  TestsLdb18.run
  TestsLdb19.run
  TestsLdb20.run
  TestsLdb21.run
  TestsLdb22.run
  TestsLdb23.run
  TestsLdb24.run
  TestsM14a.run
  TestsM14b.run
  TestsM14c.run
  TestsM15a.run
  TestsLdb12.run
  TestsAffinityConformance.run
  testStringPredicates
  TestsLdb14.run
  IO.println "all engine tests passed"
  return 0
