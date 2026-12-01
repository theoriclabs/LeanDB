# Canonical surfaces

LeanDB has **one canonical path per concern** (spec law L5, `ddd_v2_golden_spec.md` §1 and §4.1).
Every parallel surface is either `@[deprecated]` or documented here as **Internal** (a
dependency of the canonical path, not an authoring surface) or **Tooling**. New features are
added only to the canonical path, and tested only in `TestsModel/*` (and `TestsPostgres/*`).

## The authoring path

```lean
import LeanDb.Model          -- portable: LeanOntology and Lean only; compiles for LeanJS
open LeanDb.Model
```

| Concern | Canonical surface | Module |
|---|---|---|
| Domain import | `import LeanDb.Model` | `LeanDb/Model.lean` |
| Value types | `deriving Domain`; `represent T as R by enc checked dec` | `Model/Deriving.lean`, `Model/Represent.lean` |
| Entities | `deriving Entity` | `Model/Deriving.lean` |
| Uniqueness, cascade | `constraint T.c : unique …` / `constraint T.c : cascade f` | `Model/Entities.lean` |
| Indexes | `index T.i : (…)` (v0.11, LDB-1) | `Model/Entities.lean` |
| Views | `view%` (v2 in v0.11, LDB-1) → `StorageRequest.viewPage` | `Model/ViewElab.lean`, `Model/View.lean` |
| Escape hatch | `Query.queryPage` / `queryCount` / `queryDistinct` / `viewPage` (not index-checked) | `Model/DB.lean` |
| Evolving persisted data | `deriving Versioned` (below) | `Model/Versioned.lean` |
| Programs | `DB`, `Query`, `derive_requirements` | `Model/DB.lean`, `Model/Requirements.lean` |
| Backends | `LeanDb.Model.Memory`; `LeanDb.Native` (`native_schema%`, SQLite); `LeanDb.Postgres` | `Model/Memory.lean`, `LeanDb/Native.lean`, `LeanDb/Postgres.lean` |
| Schema changes | the gate: `LeanDb.Gate.openDb` / `check`, `migration%` | `Typed/Gate.lean` |

### Evolving persisted data: `deriving Versioned`

A record that is stored and whose shape will change is a closed sum of its published versions
(law L3, "Crack B"). JSON in a `String` column is not an authoring surface.

```lean
/-- Published v1 payload. Frozen: never edited, only superseded. -/
structure ProfilerOutputV1 where
  status : String
  profiles : List Profile
  deriving Domain

inductive StoredProfilerOutput where
  | v1 (output : ProfilerOutputV1)
  | v2 (output : ProfilerOutput)
  deriving Versioned

/-- Exhaustive: adding `.v3` fails to compile until every older version maps forward. -/
def StoredProfilerOutput.latest : StoredProfilerOutput → ProfilerOutput
  | .v1 o => upgrade o
  | .v2 o => o
```

* The constructors must be exactly `v1 … vN`, in order, each with one explicit,
  non-dependent payload that has `Wire`; anything else is a compile error
  (`constructors must be v1 … vN`).
* Write new values with `StoredProfilerOutput.store` (always the newest version); read through
  `latest`. `Versioned.version` and `Versioned.tags` describe a value and the type.
* Storage: one JSON TEXT column, `{"tag": "vK", "value": {<payload name>: …}}`, with the
  declared shape `versioned:v1=<schema-hash>,…`. A hash is FNV-1a 64 of the version's wire
  schema, transitively: the payload name, type identities and nested fields. Renaming or
  moving a published payload type therefore counts as a change too.
* The versioned value must be the field's type (`T` or `Option T`). Nested in a `List` or a
  record, it is stored inside an ordinary `wire:` column, whose shape changes on any append,
  so the gate refuses the append. That fails closed.
* The gate (SQLite and PostgreSQL) accepts a new shape only when it **extends** the stored one:
  every published version keeps its hash, and versions are only appended. That is a restamp,
  with no data rewrite. Removing, reordering or reshaping a published version (including
  editing a field of a type a published version reaches) is refused as
  `gate.versioned_tag_changed`. So is replacing the versioned column with a plain one. An
  existing plain column cannot become versioned in place, because its rows carry no tags.
* Like every schema change, a versioned shape only moves forward. A binary older than the
  database (a rollback past an appended version) is refused at open, with a message that says
  so; the gate never opens a database at a newer schema.
* A stored version this binary does not know decodes to
  `Validation.fail "versioned.unknown_version"`. This happens, for example, when a `v1 | v2`
  process that is already running reads a `v3` row written by a newer replica during a
  rolling deploy. The value is never returned. In memory the decode fault carries that code.
  On SQLite and PostgreSQL the read fault is a `DbFault.corruption` whose message names the
  column and the code; `DbFault.isVersionAhead` tells it apart from a corrupt row. LeanAPI
  answers `503 storage.version_ahead`, not `500 storage.corrupt`.
* Compile-time gate: `versioned_snapshot% T := "versioned:…"` (from `LeanDb.Native`) fails
  with `gate.versioned_tag_changed` unless `T`'s current shape extends the frozen snapshot.
  `#versioned_shape T` prints the current shape to freeze.

Examples: `TestsModel/VersionedTypes.lean`, `TestsModel/Versioned.lean`,
`examples/tickets-model/`. Negative fixtures: `fixtures/model/NonVersionTag.lean` and
`fixtures/model/EditedVersion.lean`.

## Internal: the engine

These modules are dependencies of the canonical path. The Native and PostgreSQL closures need
them. They are not authoring surfaces, and apps do not import them directly.

| Area | Modules |
|---|---|
| Engine core | `Core`, `Entity`, `Select`, `Pred`, `PlanElab`, `Json`, `Db`, `Migrate`, `Migration`, `Base`, `Runtime`, `Transaction{,/Core}`, `Derive` |
| Typed engine | `Typed/{Schema, State, RevisionStore, Write, Constraint, Query, ColumnQuery, Fault, Read, Txn, Laws, Link, Gate}` |
| Model bridges | `VersionedColumn` (the native column of `deriving Versioned` values) |
| Generated, not written | `deriving LeanDb.Entity` + `schema%` (`Derive.lean`, `Typed/Schema.lean`) and `unique%` / `cascade%`: `native_schema%` generates them from the model declarations |

The `LeanDb` umbrella (`import LeanDb`) gathers the engine and the tooling. It imports none of
`LeanDb.Model`, `LeanDb.Native` or `LeanDb.Postgres`.

## Tooling

`Cli`, `CliQuery`, `Client`, `Http`, `Mcp`, `Host`, `Import`, `Scaffold`, `Render`, `Freeze`:
the `leandb` executable, the per-base CLI, the HTTP/MCP adapters and the importer. These are
tools around a base, not a way to declare one.

## Deprecated and superseded

| Surface | Replaced by | Status |
|---|---|---|
| `LeanDb.Typed.Harness` (`LeanDb.Harness.*`) | `TestsModel/*` (`TestsModel.Twin`) | `@[deprecated]` since 0.11.0; removed in the next minor release |
| `LeanDb.Typed.Members` (`MemberHandle`, `Txn.includeMember`, …) | `link E.parent E.target` + `constraint E.c : unique (parent, target)` | `@[deprecated]` since 0.11.0; removed in the next minor release |
| `LeanDb.Typed.Rollback` (`Txn.denote_*_restores`) | none needed by the canonical path | `@[deprecated]` since 0.11.0; removed in the next minor release |
| Hand-written `instance : LeanDb.Indexes T`; unique constraints that exist only to back a view | `index T.i : (…)` | Deprecated; marked with LDB-1 (THE-281), which owns `Typed/Schema.lean` |
| `StorageRequest.joinViewPage`, `Query.joinViewPage` / `leftJoinViewPage`, hand-built `ViewProjection.pure … .apply` chains | `view%` v2 (`join := […]`) | Deprecated; marked with LDB-1 (THE-281), which owns `Model/{Request,DB}.lean` |
| JSON stored in a `String` column | `deriving Versioned` | Rule (law L3) |
| `docs/views_and_projections_plan.md` | this document and `ddd_v2_golden_spec.md` | Superseded (shipped in v0.10) |
| `docs/core_concepts_and_terminology.md` | this document for the authoring path | Engine concepts only |

## Tests

| Suite | Scope |
|---|---|
| `TestsModel/*` (`lake exe leandb_model_tests`, `python3 scripts/ddd_model.py`) | **Canonical.** The model in memory, on SQLite and (with `LEANDB_PG_URL`) PostgreSQL. Every new feature is tested here. |
| `TestsPostgres/*` (`lake exe leandb_pg_tests`) | **Canonical.** PostgreSQL. |
| `TestsEngine/*`, `Tests.lean` (`lake exe leandb_tests`) | Engine. `Tests.lean` is a thin runner over the topic modules in `TestsEngine/`. |
| `TestsLdb01–24`, `TestsM14a–c`, `TestsM15a`, `TestsDdd*`, `TestsAffinityConformance` | Engine, per ticket. They import only `LeanDb`; no new tests go here. |

## Examples

[`examples/tickets-model`](../examples/tickets-model/README.md) is the canonical example: a
`LeanDb.Model` domain with a versioned field, run in memory and on SQLite. The others
(`tickets`, `crm`, `shop`, `gpumarket`, `eats`, `legacy`, `dashboard`) are **engine examples**
(`deriving LeanDb.Entity` and the per-base CLI).
