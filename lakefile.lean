import Lake

open System Lake DSL

package leandb where
  version := v!"0.11.1"

-- Pinned and verified against lean4 v4.36.0; bump in lockstep with lean-toolchain.
require leansqlite from git "https://github.com/leanprover/leansqlite" @ "fed8102bf2d68d7eb1b1ec6c784cc1e0126584b7"

-- Wire codecs and checked value types for `LeanDb.Model`.
require leanontology from git "https://github.com/theoriclabs/leanontology" @ "v0.1.1"

-- Native OpenSSL/LibreSSL memory-BIO FFI for `LeanDb.Postgres` TLS, built inline so
-- downstream packages never inherit a local path dependency in `lake-manifest.json`.
target leandb_pg_tls.o pkg : FilePath := do
  let oFile := pkg.buildDir / "leandb_pg_tls.o"
  let srcJob ← inputTextFile <| pkg.dir / "packages" / "leandb-pg-tls" / "bindings" / "leandb_pg_tls.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  buildO oFile srcJob weakArgs (traceArgs := #["-fPIC", "-std=c11"]) (extraDepTrace := getLeanTrace)

extern_lib leandb_pg_tls pkg := do
  let obj ← leandb_pg_tls.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leandb_pg_tls") #[obj]

lean_lib LeanDbPgTls where
  srcDir := "packages/leandb-pg-tls"
  needs := #[leandb_pg_tls]
  precompileModules := true

-- Keep the engine, portable model, and interpreters in separate libraries.
-- A precompiled consumer of the engine must not load the model or interpreters
-- without their LeanOntology dependencies in its import closure.
@[default_target]
lean_lib LeanDb

-- The portable model alone: `lake build LeanDbModel` never compiles SQLite or TLS.
@[default_target]
lean_lib LeanDbModel where
  roots := #[`LeanDb.Model]
  -- Match the module initializer so Lake loads this as a Lean plugin after its
  -- dependencies, rather than as an external library before LeanOntology.
  libName := "leandb_LeanDb_Model"

@[default_target]
lean_lib LeanDbNative where
  roots := #[`LeanDb.Native]
  libName := "leandb_LeanDb_Native"

-- The native column of `deriving Versioned` values (engine + portable model, no SQLite).
-- Its own library so its code ships in a plugin loaded after the model, never in the engine's.
lean_lib LeanDbVersionedColumn where
  roots := #[`LeanDb.VersionedColumn]
  libName := "leandb_LeanDb_VersionedColumn"

@[default_target]
lean_lib LeanDbPostgres where
  roots := #[`LeanDb.Postgres]
  libName := "leandb_LeanDb_Postgres"

-- Regression: precompiled consumers can load the client and native interpreter.
lean_lib FixturePrecompiled where
  globs := #[.one `FixturePrecompiled, .one `FixturePrecompiled.Native, .one `FixturePrecompiled.Postgres]
  precompileModules := true

-- Per-ticket test modules (TestsLdbNN) the `leandb_tests` exe imports.
lean_lib TestsLdb01
lean_lib TestsLdb12
lean_lib TestsLdb14
lean_lib TestsLdb15
lean_lib TestsLdb16
lean_lib TestsLdb17
lean_lib TestsLdb18
lean_lib TestsLdb19
lean_lib TestsLdb20
lean_lib TestsLdb21
lean_lib TestsLdb22
lean_lib TestsLdb23
lean_lib TestsLdb24
lean_lib TestsM14a
lean_lib TestsM14b
lean_lib TestsM14c
lean_lib TestsM15a

lean_lib TestsDdd

-- DDD milestone 2 native checks (migration gate, Rsvp entity); run by
-- `leandb_ddd_tests` after the milestone 1 checks.
lean_lib TestsDddM2

lean_exe leandb_ddd_tests where
  root := `TestsDdd

-- `LeanDb.Model` tests: the data model (represent, entities, constraints, links,
-- Changes) and its programs run in memory and on SQLite (`LeanDb.Native`).
lean_lib TestsModel

lean_exe leandb_model_tests where
  root := `TestsModel

lean_lib TestsPostgres

lean_exe leandb_pg_tests where
  root := `TestsPostgres

lean_lib CheckAxioms where
  srcDir := "scripts"

lean_lib FixturePortable

-- R1: affinity conformance (`Migration.affinityOf` vs SQLite's behavior).
lean_lib TestsAffinityConformance

-- Engine test suites, split by topic (`TestsEngine.*`); `Tests.lean` runs them.
lean_lib TestsEngine where
  globs := #[.submodules `TestsEngine]

lean_exe leandb_tests where
  root := `Tests

lean_exe leandb where
  root := `Main
