import Lake

open System Lake DSL

package leandb_pg_tls where
  version := v!"0.10.0"

target leandb_pg_tls.o pkg : FilePath := do
  let oFile := pkg.buildDir / "leandb_pg_tls.o"
  let srcJob ← inputTextFile <| pkg.dir / "bindings" / "leandb_pg_tls.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  buildO oFile srcJob weakArgs (traceArgs := #["-fPIC", "-std=c11"]) (extraDepTrace := getLeanTrace)

extern_lib leandb_pg_tls pkg := do
  let obj ← leandb_pg_tls.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "leandb_pg_tls") #[obj]

@[default_target]
lean_lib LeanDbPgTls where
  needs := #[leandb_pg_tls]
  precompileModules := true
