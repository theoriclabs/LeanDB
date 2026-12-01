# LeanDB

**Strongly typed SQL in Lean 4.**

Define your data and queries in Lean. Store portable model data in SQLite or PostgreSQL.

- Types describe your data and its rules.
- The compiler checks query inputs and result types.
- Reads validate stored values.
- Schema changes produce migration plans.

![LeanDB architecture: typed requests become SQL, and stored rows are validated before returning to the application.](docs/images/leandb-architecture.svg)

## Setup

Install [elan](https://github.com/leanprover/elan), the Lean toolchain manager.
Then build LeanDB:

```bash
git clone https://github.com/theoriclabs/LeanDB.git leandb
cd leandb
lake build leandb
```

SQLite is bundled. The first build takes a few minutes. Lake fetches
[leanontology](https://github.com/theoriclabs/leanontology) at the revision
pinned in `lakefile.toml`.
Start with the [tickets example](examples/tickets/README.md).

### HTTP clients

To call a served LeanDB base from Lean, add the opt-in [HTTP client package](packages/leandb-http/README.md)
from the same LeanDB tag. The [dashboard example](examples/dashboard/Main.lean)
runs the same typed query locally, over stdio, and over authenticated HTTP.

## Typed data

Define tables as Lean structures. Use a codec to validate custom fields.
This codec rejects empty titles when reading SQLite rows or JSON:

```lean
import LeanDb

open LeanDb

structure Title where
  raw : String
  deriving Repr, DecidableEq, Ord

def Title.make (s : String) : Except String Title :=
  let title := s.trimAscii.toString
  if title.isEmpty then .error "title must be nonempty" else .ok ⟨title⟩

instance : ColCodec Title := ColCodec.via (·.raw) Title.make

inductive Status where
  | backlog | inProgress | done
  deriving Repr, DecidableEq, Ord, LeanDb.ClosedEnum

structure User where
  name : String
  deriving Repr, LeanDb.Entity

structure Ticket where
  title    : Title
  status   : Status := .backlog
  reporter : Ref User
  deriving Repr, LeanDb.Entity
```

`Ref User` is a typed foreign key.
`deriving LeanDb.Entity` generates the table schema and row codecs.
Defaults and foreign keys come from the same declarations.

Entities with the same short name can select distinct SQL table names:

```lean
@[leandb_table "workspace_snapshot"]
structure Workspace.Snapshot where
  title : String
  deriving LeanDb.Entity
```

Set `leandb_table` before deriving the native entity. For an imported
portable model, use `attribute [leandb_table "workspace_snapshot"] Workspace.Snapshot`
in the native package before `native_schema%`. References, child tables, and
indexes use the selected name. Existing entities keep their default names;
changing an existing table name requires a migration.

## Typed queries

The table list determines the query's input and result types.
This query joins tickets with their reporters:

```lean
def activeTickets : DbM (Array (Stored Ticket × Stored User)) :=
  select [Ticket, User]
    (fun (ticket, user) =>
      ticket.val.reporter == user.ref && ticket.val.status != .done)
    (.key fun (ticket, _) => ticket.val.title)

-- A predicate for the wrong table does not compile.
#check_failure
  select [User] (fun (ticket : Stored Ticket) => ticket.val.status == .done)
```

LeanDB translates supported expressions into SQL.
It always applies the original Lean predicate to the decoded rows.
Expressions it cannot translate run in Lean.
Use `log` to see the generated query plans.

## Schema migrations

Edit a type to change the schema. For example, add an optional assignee:

```diff
 structure Ticket where
   title    : Title
   status   : Status := .backlog
   reporter : Ref User
+  assignee : Option (Ref User)
   deriving Repr, LeanDb.Entity
```

Rebuild your base. Run `migrate status` to inspect the plan.
Run `migrate apply` to apply it.

Automatic migrations need an `Option` type or a default for new columns.
Migrations run in transactions and create backups by default.
Dropping tables or columns requires `--allow-destructive`.

Use `migrate freeze` to version the schema.
Typed row transformations handle changes that need custom conversion.
See the [legacy example](examples/legacy/README.md) for a full migration.

## Create a base

A *base* is a Lean package with tables, queries, and a CLI.
An *instance* is the SQLite file it uses.

From the repository root:

```bash
./.lake/build/bin/leandb new notes --out ../notes --leandb-path "$PWD"
cd ../notes
lake build
./.lake/build/bin/notes seed
./.lake/build/bin/notes query drafts
```

The generated package includes types, queries, and tests.
Use `--db <path>` before the verb, or `LEANDB_DB`, to choose an instance.

## Import a SQLite database

From the repository root, generate a base from an existing database:

```bash
./.lake/build/bin/leandb import-sqlite inventory.db \
  --name inventory --out ../inventory --require-path "$PWD"
```

LeanDB derives types from the stored schema.
You can then add stronger validation to those types.
Unsupported features are listed in the generated `IMPORT.md`.
See the [legacy example](examples/legacy/README.md) to adopt and migrate a file.

## The CLI every base gets

Run `<base> help` for table names, queries, and arguments.
Commands return JSON. Quote JSON arguments in your shell.

| Command | Purpose |
|---|---|
| `schema` | Show the derived schema. |
| `version` | Check whether code and database schemas match. |
| `insert <table> <json>` | Validate and insert a row. |
| `get <table> <id>` | Read a row. |
| `update <table> <id> <json>` | Validate and apply a partial update. |
| `delete <table> <id>` | Delete a row. |
| `rows <table> [--eq col=value] [--limit n]` | List or filter rows. |
| `query <name> [args…]` | Run a registered query. |
| `seed` | Load the base's sample data. |
| `migrate status` / `migrate apply` | Inspect or apply schema changes. |
| `migrate freeze` | Save a schema version. |
| `migrate history` / `migrate rollback` | Show migrations or restore the last migration backup. |
| `backup` / `restore <file>` | Save or restore a database copy. |
| `log [n]` | Show recent query plans and outcomes. |
| `log prune <keep>` | Delete older audit entries, keeping the newest count. |
| `serve` | Serve JSON requests over standard input and output. |
| `serve --mcp` | Expose tables and queries as MCP tools. |
| `serve --http <port>` | Serve the same API over HTTP. |

Exit codes: `0` for success, `2` for database errors, `3` for usage errors,
and `4` for schema or migration history mismatches.

HTTP servers (`serve --http` and `leandb host`) accept request bodies up to
**2 MiB** by default. Set `LEANDB_HTTP_MAX_BODY_BYTES` to a positive byte count
before starting the server to change this limit. The startup JSON reports
`max_body_bytes`; an invalid setting stops startup with exit code `3`.
Oversized bodies receive HTTP `413`. The limit applies while receiving both
Content-Length and chunked requests, before JSON parsing or database dispatch.
Authentication still runs before the handler reads a body; `/healthz` remains
available without a token. Tokenless HTTP is **loopback-dev-only**: binding
a non-loopback address without `--auth-token` / `$LEANDB_TOKEN` is refused
at startup. On a loopback bind, `Host`/`Origin` must also be loopback, and
JSON-body routes require `Content-Type: application/json`.

Dispatch is serialized by a gate instead of a raw lock: requests take the
engine one at a time in arrival order, and a waiting request does not tie
up a server thread. The long file-level verbs — `backup`, `restore`, and
the destructive `migrate apply` / `migrate rollback` (also through `/rpc`)
— hold the engine for their whole run. Any other verb that has waited 5
seconds behind them answers HTTP `503` with `Retry-After: 1` instead of
queueing indefinitely; behind an ordinary verb, however slow (a large
query, `seed`, `migrate status`), it keeps waiting and is served.
`/healthz` never waits on the gate, so orchestrator probes stay fast while
a multi-second backup runs. A `restore` or `migrate rollback` refused
because another process is writing to the database file answers the same
`503` with `Retry-After`: its error code is also `busy`.

### Audit log storage and migration impact

The audit log is **unbounded by default** and is included in database backups.
To opt into retention, set `LEANDB_LOG_MAX` to the number of recent entries to
keep. Pruning runs when the database opens and every `min(128, keep)` logged
operations on each connection, so a long-running connection can temporarily
retain up to 127 extra entries. `0` clears existing history at open and disables
new log entries; `unlimited` preserves all history. Pruning is irreversible
unless a backup contains the removed entries. It frees SQLite pages for reuse;
it does not shrink the database file immediately.

For one-off maintenance, `<base> log prune 10000` keeps the newest 10,000
entries; `log prune 0` clears the log. This changes no retention setting and
does not delete application rows or migration history.

Migration impact reports inspect the newest **1,000 logged selects** by default.
Set `LEANDB_LOG_IMPACT_LIMIT` to change the window (`0` skips historical scans).
The `impact_log` object reports `limit`, `scanned`, `truncated`, and `skipped`.
`logged_runs` and `unregistered_runs` count only that window, not lifetime use;
static footprints of registered queries are still checked in full. No plans
are scanned when there are no changed columns. Successful migration-apply
responses and already-current schemas do not generate an impact report.

Base authors can set `log := { maxEntries := some 10000, impactLimit := 1000 }`
on `LeanDb.Base`; library callers can pass the same `LogConfig` to `openDb` or
`openDbRaw`. Environment settings override those defaults at connection open,
including after restore. Counts must be nonnegative integers below
`9223372036854775807`; invalid settings fail before the database is opened.

## A portable data model

`LeanDb.Model` describes a domain once: entities, checked value types, unique
and cascade constraints, links, and storage programs (`DB`, `Query`). It does
not use SQLite, so it also compiles for the browser.

```lean
import LeanDb.Model
open LeanDb.Model

structure Member where
  name  : Name
  email : Email
  deriving Entity

constraint Member.uniqueEmail : unique email

def join (name : Name) (email : Email) : DB (Except Member.Conflict (Ref Member)) :=
  Member.insert { name, email }
```

The same programs run in memory (`LeanDb.Model.Memory`), on SQLite
(`LeanDb.Native`), and on PostgreSQL (`LeanDb.Postgres`). Import
`LeanDb.Postgres` to declare `native_schema% MemberSchema := Member` and generalize `join`
with `derive_requirements join` once for both SQL interpreters.
On PostgreSQL, run `LeanDb.Postgres.verify (LeanDb.IsSchema.specs MemberSchema)`
before serving requests. Pass a bounded pool and the generalized program
to `LeanDb.Postgres.runCommandOn (s := MemberSchema) pool (join.withResources join.Requirements.infer name email)`.

Use PostgreSQL 15 or newer. CI exercises PostgreSQL 16. The built-in
PostgreSQL transport uses TCP with SCRAM authentication for local development
and explicitly configured private networks. For encryption, supply a TLS
transport through `PoolConfig.makeTransport`. Use SCRAM passwords whose
UTF-8 bytes are unchanged by SASLprep. PostgreSQL identity sequences can leave
gaps after rollbacks or concurrent conflicts. PostgreSQL text columns reject
U+0000. Structured values can represent it as escaped JSON.
Set `LEANDB_PG_URL` to a PostgreSQL test database with permission to create schemas
to add the live PostgreSQL checks to `python3 scripts/ddd_model.py` and
`lake exe leandb_pg_tests`.

A stored record whose shape will change is a closed sum of its published versions,
not JSON in a `String` column:

```lean
inductive StoredDescription where
  | v1 (description : DescriptionV1)
  | v2 (description : Description)
  deriving Versioned

def StoredDescription.latest : StoredDescription → Description
  | .v1 d => { markdown := d.text, acceptance := [] }
  | .v2 d => d
```

Old rows keep decoding as `.v1`. New values are written with `StoredDescription.store`.
The schema gate accepts appended versions and refuses any edit to a published one
(`gate.versioned_tag_changed`). A version newer than the running binary reads as
`versioned.unknown_version`. See [canonical surfaces](docs/CANONICAL_SURFACES.md).

## Examples

[tickets-model](examples/tickets-model/README.md) is the canonical example: a
`LeanDb.Model` domain run in memory and on SQLite. Start there for new code. The
others are **engine examples** (`deriving LeanDb.Entity` and the per-base CLI).

| Example | Shows |
|---|---|
| [tickets-model](examples/tickets-model/README.md) | Tickets on `LeanDb.Model`: entities, a unique constraint, a versioned field, the same programs in memory and on SQLite. |
| [tickets](examples/tickets/README.md) | Engine example: an issue tracker with typed references and joins. |
| [crm](examples/crm/README.md) | Queries across companies, contacts, and asks. |
| [shop](examples/shop/README.md) | Basket joins and inventory filtering. |
| [gpumarket](examples/gpumarket/README.md) | Hardware facts and model-serving estimates at scale. |
| [eats](examples/eats/README.md) | Menus, opening hours, and configurable offers. |
| [legacy](examples/legacy/README.md) | Importing SQLite data and writing typed migrations. |
| [dashboard](examples/dashboard/Main.lean) | Calling typed queries locally, over stdio, and over HTTP. |

## Development

Run the model tests (the canonical suites) and the engine tests (`Tests.lean` runs the
topic modules in `TestsEngine/`):

```bash
python3 scripts/ddd_model.py
lake build leandb_tests
./.lake/build/bin/leandb_tests
```

## Documentation

- [Canonical surfaces](docs/CANONICAL_SURFACES.md): the one authoring path per concern, and what is internal, tooling or deprecated.
- [Core concepts](docs/core_concepts_and_terminology.md): types, bases, queries, and migrations (the engine).
- [Terminology](docs/terminology.md): a short glossary.
- [Roadmap](docs/roadmap.md): current support and future work.
- [B2T2 evaluation](benchmarks/b2t2/README.md): what the table-type benchmark shows about LeanDB's strengths and gaps.

See the [source](LeanDb/) and [release guide](RELEASING.md) for development details.
