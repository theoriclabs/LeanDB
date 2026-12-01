import LeanDb.Core
import LeanDb.Entity
import LeanDb.Derive
import LeanDb.Select
import LeanDb.Pred
import LeanDb.PlanElab
import LeanDb.Db
import LeanDb.Transaction
import LeanDb.Runtime
import LeanDb.Json
import LeanDb.Migrate
import LeanDb.Render
import LeanDb.Migration
import LeanDb.Freeze
import LeanDb.Base
import LeanDb.Cli
import LeanDb.CliQuery
import LeanDb.Http
import LeanDb.Client
import LeanDb.Mcp
import LeanDb.Host
import LeanDb.Import
import LeanDb.Scaffold
import LeanDb.Typed.Schema
import LeanDb.Typed.State
import LeanDb.Typed.Query
import LeanDb.Typed.Fault
import LeanDb.Typed.Read
import LeanDb.Typed.Write
import LeanDb.Typed.Txn
import LeanDb.Typed.Harness
import LeanDb.Typed.Laws
import LeanDb.Typed.Members
import LeanDb.Typed.Constraint
import LeanDb.Typed.Rollback
import LeanDb.Typed.Link
import LeanDb.Typed.Gate

/-! # `LeanDb`: the engine and tooling umbrella

**Not the authoring surface.** New domain code imports `LeanDb.Model` (the portable data model:
`deriving Entity`, `constraint`, `index`, `view%`, `deriving Versioned`) and a backend,
`LeanDb.Native` (SQLite) or `LeanDb.Postgres`. This umbrella imports none of them.

What it gathers:

* **Engine internals** — a dependency of the canonical path, not an authoring surface:
  `Core`, `Entity`, `Select`, `Pred`, `PlanElab`, `Json`, `Db`, `Migrate`, `Migration`, `Base`,
  `Runtime`, `Transaction`, `Derive`, and `Typed/{Schema, State, RevisionStore, Write,
  Constraint, Query, ColumnQuery, Fault, Read, Txn, Laws, Link, Gate}`. `deriving LeanDb.Entity`
  and `schema%` are what `native_schema%` generates; apps do not write them.
* **Tooling** — `Cli`, `CliQuery`, `Client`, `Http`, `Mcp`, `Host`, `Import`, `Scaffold`,
  `Render`, `Freeze`.
* **Deprecated** (removed in the next minor release) — `Typed/{Harness, Members, Rollback}`,
  reachable only from here.

See `docs/CANONICAL_SURFACES.md`. -/
