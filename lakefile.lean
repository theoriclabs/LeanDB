import Lake

open System Lake DSL

package leandb where
  version := v!"1.0.0"

-- Pinned and verified against lean4 v4.36.0; bump in lockstep with lean-toolchain.
require leansqlite from git "https://github.com/leanprover/leansqlite" @ "fed8102bf2d68d7eb1b1ec6c784cc1e0126584b7"

-- OpenSSL/LibreSSL memory-BIO TLS FFI compiled ONLY when LeanDbPostgres is built.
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

-- 1. Pure zero-FFI algebraic core (0 C FFI, 0 SQLite, 0 TLS, LeanJS-portable).
@[default_target]
lean_lib LeanDbData where
  roots := #[`LeanDb.Data, `LeanOntology]
  libName := "leandb_LeanDb_Data"

-- 2. Shared SQL planner + SchemaGate + Embedded SQLite WAL + PubSub + Queue + Database S.
@[default_target]
lean_lib LeanDbSqlite where
  roots := #[`LeanDb.PubSub, `LeanDb.Sql.Planner, `LeanDb.Sql.SchemaGate,
             `LeanDb.Database, `LeanDb.Queue,
             `LeanDb.Sqlite.Pool, `LeanDb.Sqlite.Backend]
  libName := "leandb_LeanDb_Sqlite"

-- 3. Native PostgreSQL v3 wire-protocol backend (JSONB/BYTEA, LISTEN/NOTIFY).
lean_lib LeanDbPostgres where
  roots := #[`LeanDb.Postgres]
  libName := "leandb_LeanDb_Postgres"

-- 4. Umbrella library (`import LeanDb`).
@[default_target]
lean_lib LeanDb where
  roots := #[`LeanDb]

-- Qualification & build-gate executables/libraries.
lean_lib DataClosure where
  srcDir := "scripts"
  roots := #[`DataClosure]

lean_lib CheckAxioms where
  srcDir := "scripts"
  roots := #[`CheckAxioms]

lean_lib ExamplesV1 where
  srcDir := "examples"
  roots := #[`Quality, `Billing, `Jobs, `Contacts]

lean_lib Tests where
  roots := #[`Tests.PostgresTls, `Tests.PostgresHardening, `Tests.Catalog, `Tests.Differential, `Tests.Main]

lean_exe leandb_v1_tests where
  root := `Tests.Main
