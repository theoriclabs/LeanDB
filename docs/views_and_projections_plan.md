# LeanDB v0.10: Portable Views, SQL Projections & Live Entity Invalidation

> **Superseded — shipped in v0.10.0.** This was the v0.10 plan. It is kept as a historical
> record: some paths below no longer exist (`LeanDb/ViewElab.lean` is
> `LeanDb/Model/ViewElab.lean`; `LeanDb/Typed/ScaledInt.lean` is `LeanDb/Model/ScaledInt.lean`).
> For the current authoring surface see [CANONICAL_SURFACES.md](CANONICAL_SURFACES.md); for
> `view%` v2, `index` and `deriving Versioned` (v0.11) see the DDD v2 golden spec,
> `tsim/docs/ddd_v2_golden_spec.md`.

**Status:** Shipped in `v0.10.0` (superseded; see the note above)
**Epic:** [THE-228](https://linear.app/theoric/issue/THE-228/leandb-v010-portable-views-sql-projections-and-live-entity)
**Master Roadmap:** [leandb_leanreact_views_roadmap.md](../../tsim/docs/leandb_leanreact_views_roadmap.md)
**Downstream Consumers:**
- LeanAPI v0.7 ([THE-231](https://linear.app/theoric/issue/THE-231/leanapi-v07-typed-query-params-view-streaming-sse-caching-and-dbapi)) — `leanapi/docs/VIEWS_AND_STREAMS_PLAN.md`
- LeanReact v0.5 ([THE-229](https://linear.app/theoric/issue/THE-229/leanreact-v05-leandb-views-viewtable-playground-workbench-and-ssr)) — `lean-react/docs/LEANDB_VIEWS_AND_PLAYGROUND_PLAN.md`
- TSim Web v3 ([THE-230](https://linear.app/theoric/issue/THE-230/tsim-web-v3-leandb-benchmarks-view-and-interactive-virtual-profiler)) — Benchmarks LeanDB View & Virtual Profiler Playground

---

## 1. Why This Milestone Exists

`LeanDB v0.9.0` already ships two strong layers:

1. **Native SQL-pushed `LeanDb.Typed` (`schema%`)**: supports `where'`, `orderBy`, `join`, `withWindow`, `execCount`, `exact_plan`, and `SqlOrd` (`LeanDb/Typed/Query.lean`) — already powering TSim's `ApiSchema` and `FactorySchema`.
2. **Portable `LeanDb.Model` (Memory / SQLite / Postgres)**: supports `HasColumnResource` (`claimNextWhere`), `lockRows`, `notify`, `Notifier`/`PubSub`/`Subscription` (`LeanDb/Postgres/Listener.lean`), and checked value types across all three interpreters.

However, building **data-dense UI views** (benchmark tables, leaderboards, search/filter dashboards, live trace tables) on top of `LeanDb.Model` and `LeanDb.Typed` still hits three structural walls:

1. **Full-table scans in `LeanDb.Model`:** `LeanDb/Model/Request.lean` only exposes four read constructors (`find`, `findBy` for unique columns, `select` returning the entire table, and `linkField`). Any filtered, ordered, or paginated view must call `select` and filter/sort in Lean memory.
2. **No SQL column projection (`SELECT *` only):** As noted in [roadmap.md](roadmap.md), `select` always loads complete entity rows — including large JSON/text blobs or secret columns like `PasswordHash` — and there is no declarative `view%` construct that generates a narrow `Wire`-safe row type, closed `OrderField` enum, and `SELECT id, col1, col2, ...` SQL query.
3. **No fixed-point numeric type & manual invalidation:** LeanJS intentionally excludes `Float`, while `Int`/`Nat` carry no scale metadata for `SqlOrd` sorting and decimal display (e.g., `2.65 μs`, `-4.3%`). Meanwhile `Notifier` (`v0.9.0`) requires hand-written `notify` calls in every mutation rather than automatic commit-time entity-revision notifications.

---

## 2. Workstreams & Tickets

```mermaid
flowchart LR
    T232["THE-232 (LDB-V1)<br/>queryPage / queryCount / queryDistinct<br/>Memory + SQLite + Postgres"]
    T233["THE-233 (LDB-V2)<br/>Declarative view% SQL Projections<br/>Closed OrderField & Index Checks"]
    T234["THE-234 (LDB-V3)<br/>ScaledInt (SqlOrd) & Automatic<br/>Entity-Commit Notifier"]

    T232 --> T233
```

| Track | Linear Ticket | Summary | Blocked By |
|---|---|---|---|
| **LDB-V1** | [THE-232](https://linear.app/theoric/issue/THE-232/leandb-v010-13-portable-column-evidenced-querypage-querycount-and) | Portable column-evidenced `queryPage`, `queryCount`, and `queryDistinct` across Memory, SQLite, and Postgres | — |
| **LDB-V2** | [THE-233](https://linear.app/theoric/issue/THE-233/leandb-v010-23-declarative-viewpercent-sql-column-projections-closed) | Declarative `view%` SQL column projections, closed `OrderField` enums & index checks | `THE-232` |
| **LDB-V3** | [THE-234](https://linear.app/theoric/issue/THE-234/leandb-v010-33-fixed-point-scaledint-sqlord-and-automatic-entity) | Fixed-point `ScaledInt` (`SqlOrd`) & automatic entity-commit `Notifier` invalidation | — |

---

## 3. Detailed Technical Design

### LDB-V1 — Portable Column-Evidenced `queryPage`, `queryCount` & `queryDistinct` ([THE-232](https://linear.app/theoric/issue/THE-232/leandb-v010-13-portable-column-evidenced-querypage-querycount-and))

**Design principle:** Reuse the exact `HasColumnResource` pattern proven by `claimNextWhere` in `v0.9.0` (`LeanDb/Model/Resources.lean`, `LeanDb/Model/Concurrency.lean`) so every filtered/sorted column is statically checked against `Queryable` / `Sortable` evidence and **never** admits `PasswordHash` or non-SQL columns.

#### New IR & Primitives
- **Files to edit / add:**
  - `LeanDb/Model/Filter.lean` *(new)* — portable typed predicate & ordering IR:
    ```lean
    inductive CmpOp where | eq | ne | lt | le | gt | ge | likePrefix | ilikeContains
    inductive OrderDir where | asc | desc
    structure ColFilter (E : Type) where
      col   : ColumnName E
      op    : CmpOp
      value : SqlParam
      ev    : QueryableColumn E col -- forbids PasswordHash / opaque blobs
    structure OrderSpec (E : Type) where
      col   : ColumnName E
      dir   : OrderDir
      ev    : SortableColumn E col
    structure PageCursor where
      sortVal : Option SqlParam
      lastId  : String
    structure PageResult (α : Type) where
      rows       : Array α
      nextCursor : Option PageCursor
      totalCount : Option Nat := none
    ```
  - `LeanDb/Model/Request.lean` — add three `StorageRequest` constructors:
    - `queryPage (E : Type) (filters : List (ColFilter E)) (order : OrderSpec E) (limit : Nat) (cursor : Option PageCursor)`
    - `queryCount (E : Type) (filters : List (ColFilter E))`
    - `queryDistinct (E : Type) (col : ColumnName E) (filters : List (ColFilter E))`
  - `LeanDb/Model/DB.lean` — expose ergonomic `DB.queryPage`, `DB.queryCount`, `DB.queryDistinct` helpers (enforcing `limit ≤ maxPageLimit` and tie-breaking every order by `(order.col, id)` for deterministic keyset pagination).
  - `LeanDb/Model/Requirements.lean` — declare column-resource requirements so `LeanApi.Core.Publish` (`THE-235`) can statically verify every queried column and table.

#### Three-Backend Execution
- **Memory (`LeanDb/Model/Memory.lean`):** reference semantics (canonical truth for differential tests).
- **SQLite (`LeanDb/Native/Operations.lean`, `LeanDb/Native/Interpreter.lean`):** compile to parameterized `WHERE ... AND (col, id) > (?, ?) ORDER BY col ASC, id ASC LIMIT ? + 1` (fetching `limit + 1` rows to compute `nextCursor` without a second round-trip).
- **Postgres (`LeanDb/Postgres/Operations.lean`, `LeanDb/Postgres/Interpreter.lean`):** compile identically using `$1, $2, ...` bindings and Postgres tuple comparisons `(col, id) > ($k, $k+1)`.

#### Security & Correctness Gates
- Negative compile-time fixture in `fixtures/model/`: attempting `ColFilter` or `OrderSpec` on a `PasswordHash` field MUST fail typechecking.
- Differential test suite running identical `queryPage` / `queryCount` / `queryDistinct` workloads across Memory, SQLite, and Postgres and asserting exact row-order, cursor-walk, and count parity.

---

### LDB-V2 — Declarative `view%` SQL Column Projections, Closed `OrderField` & Index Checks ([THE-233](https://linear.app/theoric/issue/THE-233/leandb-v010-23-declarative-viewpercent-sql-column-projections-closed))

Fulfils `docs/roadmap.md` (*"Add SQL projections for individual fields"*), and eliminates boilerplate DTO duplication between LeanDB entities, LeanAPI endpoints, and LeanReact `ViewTable`s.

#### Declarative Surface (`LeanDb/ViewElab.lean`, `LeanDb/Model/View.lean`)

```lean
view% BenchmarkRow from Benchmark where
  fields       := [id, kernel, kind, actualNs, simulatedNs, errorBps]
  filterBy     := [gpu : GpuTarget, kind : Option KernelKind]
  orderBy      := [actualNs, simulatedNs, errorBps, kernel]
  defaultOrder := .asc .actualNs
  page         := .cursor (defaultLimit := 100, maxLimit := 500)
  requireIndex := true
```

#### Generated Artifacts
From one `view%` declaration, the elaborator emits:
1. **`structure BenchmarkRow`** (`deriving Domain, BEq, Repr`) containing **only** the listed `fields` (each verified to have `Wire` + `HasColumnResource` — projecting `PasswordHash` or non-`Wire` internal blobs is a compile error).
2. **`inductive BenchmarkRow.OrderField`** — a closed finite enum (`| actualNs | simulatedNs | errorBps | kernel`) usable directly as a `QueryParam` in `LeanAPI` (`THE-236`) and as `SortKey` in `LeanReact.ViewTable` (`THE-240`).
3. **`structure BenchmarkRow.Params`** — `{ gpu : GpuTarget, kind : Option KernelKind := none, order : OrderField := .actualNs, dir : OrderDir := .asc, limit : Nat := 100, cursor : Option PageCursor := none }`.
4. **`def BenchmarkRow.query : BenchmarkRow.Params → Read / DB (PageResult BenchmarkRow)`** — executes true SQL column projection (`SELECT id, kernel, kind, actual_ns, simulated_ns, error_bps FROM benchmark WHERE ...`) instead of `SELECT *`.
5. **Index verification:** when `requireIndex := true`, check at elaboration time that every `(filterBy, orderBy)` prefix is backed by a declared index in `LeanDb.Indexes` (or emit a warning when `false`).

#### Dual-Layer Compatibility (`LeanDb.Model` + Native `schema%`)
- Works over both `LeanDb.Model.Entity` (for `app%` apps) and `LeanDb.Entity` / `schema%` (for proved services like `TSimInterfaces/Db.lean` and `TSimFactory/Db.lean`).
- Optional FK join projections (`join := [run : BenchmarkRun on runId]`) compile to `INNER JOIN` / `LEFT JOIN` column selects on SQLite and Postgres and map lookups in Memory.

---

### LDB-V3 — Fixed-Point `ScaledInt` (`SqlOrd`) & Automatic Entity-Commit `Notifier` ([THE-234](https://linear.app/theoric/issue/THE-234/leandb-v010-33-fixed-point-scaledint-sqlord-and-automatic-entity))

#### 1. Fixed-Point `ScaledInt (decimals : Nat)` (`LeanDb/Model/ScaledInt.lean`, `LeanDb/Typed/ScaledInt.lean`)
- **Representation:** `structure ScaledInt (decimals : Nat) where raw : Int deriving BEq, Ord, DecidableEq, Repr` (stores integer micro-units / nanos / basis points — e.g., `ScaledInt 3` for `2.650 μs` stored as `2650`, `ScaledInt 2` for `-4.30%` stored as `-430`).
- **SQL & Wire behavior:**
  - Stored as exact SQL `INTEGER` / `BIGINT` on SQLite and Postgres.
  - Implements `SqlOrd` (`ORDER BY actual_ns ASC` sorts numerically in SQL with zero float drift or string lexicographic bugs).
  - Portable `Wire` / `Domain` codec serializes deterministically and stays 100% inside the `LeanJS` portable subset (paired with signed formatting helpers in `LeanReact` `THE-240`).
- **Arithmetic & Error Helpers:** exact `diff`, `abs`, and deterministic signed percentage/bps calculation in pure Lean without touching `Float`.

#### 2. Automatic Entity-Commit `Notifier` Invalidation (`LeanDb/Model/Invalidation.lean`, `LeanDb/Native/Interpreter.lean`, `LeanDb/Postgres/Interpreter.lean`, `LeanDb/Postgres/Listener.lean`)
- Track per-entity monotonic revision counters (`entityRevision : EntityName → Nat`) updated atomically on every committed `insert`, `update`, `patch`, `delete`, or `claimNext` touching entity `E`.
- When a transaction commits (and **never** on rollback), automatically emit a lightweight invalidation event `{ entity : String, revision : Nat, scope : Option String }` on channel `leandb:inv:<entity>`:
  - **Postgres:** `PERFORM pg_notify('leandb_inv', payload)` inside the committing transaction, received via `LeanDb.Postgres.Listener` across all app instances.
  - **SQLite / Memory:** broadcast to in-process `PubSub` / `Notifier` subscribers strictly after `COMMIT` succeeds.
- Zero row payload is ever placed on the notification channel (avoiding 8 KB Postgres `NOTIFY` limits and preventing cross-tenant data leakage); clients re-query through authorized endpoints or check `ETag` (`THE-237`).

---

## 4. Verification & Release Gate (`LeanDB v0.10.0`)

Before tagging `v0.10.0` (which unblocks `LeanAPI v0.7` `THE-235` and `LeanReact v0.5` `THE-240`):

1. **Three-backend parity suite:** Every `queryPage`, `queryCount`, `queryDistinct`, `view%`, and `ScaledInt` test passes identically on Memory, SQLite, and Postgres.
2. **Negative compile-time fixtures:**
   - `PasswordHash` / non-`Wire` column in `ColFilter`, `OrderSpec`, or `view% fields` fails to elaborate.
   - Missing index under `requireIndex := true` fails to elaborate.
3. **Commit-only invalidation proof/test:** Rolled-back transactions emit **zero** `Notifier` invalidation events; committed transactions bump `entityRevision` monotonically and deliver to active `Listener` subscribers.
4. **SQL inspection tests:** Assert generated SQL for `view%` selects only projected columns (never `SELECT *`) and preserves `exact_plan` pushdown.
5. **All existing `v0.9.0` release checks (`RELEASING.md`) pass without regressions.**
