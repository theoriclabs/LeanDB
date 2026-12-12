# LeanDB

LeanDB lets you store ordinary Lean values, query them with Lean functions, and run the same transactions in memory, on SQLite, or on PostgreSQL. A `View` is a function from an input to a read-only `Query`. Writes live in `Tx`.

**Upgrading from 0.x?** Version 1 changes both the API and the storage layout. Read [Migrating to 1.0](MIGRATION.md) before opening a database.

## Install

Use Lean `v4.36.0`. Add this dependency to `lakefile.lean` and run `lake update`.

```lean
require leandb from git "https://github.com/theoriclabs/LeanDB" @ "v1.0.0"
```

Import `LeanDb.Data` for pure types, queries, transactions and snapshots. Import `LeanDb` for database handles and the SQL backends. Native builds use a C compiler and the pinned Lean SQLite package. The PostgreSQL TLS adapter loads OpenSSL or LibreSSL at runtime.

## An indexed view

This example stores a book edition once, even when an importer submits it repeatedly. Run it with `lake env lean --run examples/Books.lean`. It prints `1`.

```lean
import LeanDb

open LeanDb

structure Book where
  title : String
  edition : Nat
  deriving Repr, BEq, Fact

def books : Table Book :=
  (Table.create Book "books").contentAddressed.indexCol "title" (·.title)

abbrev Catalog := Schema.of [books]

def editions : View Catalog String Nat := fun title =>
  (Query.fromTable books)
    |>.wherePred (where% (fun r => r.val.title == title))
    |>.requireIndex
    |>.count

def main : IO Unit := do
  let db ← Database.inMemory Catalog
  try
    let .ok _ ← db.tx (Tx.intern books ⟨"Types", 1⟩)
      | throw (IO.userError "insert failed")
    match ← db.query (editions "Types") with
    | .ok n => IO.println n
    | .error e => throw (IO.userError e.message)
  finally
    db.close
```

To persist the same catalog, replace the `Database.inMemory` line with the following two lines.

```lean
  let .ok db ← Database.openSqlite Catalog "catalog.sqlite"
    | throw (IO.userError "open failed")
```

`Database.openPostgres Catalog url` accepts a PostgreSQL connection URL and returns the same typed result. See the [catalog tests](Tests/Catalog.lean) for a complete example with two tables and a version check on each reference.

## Working with data

| Need | API |
| --- | --- |
| Store records, recursive inductives, refinements or decidable proof fields | `deriving Fact`, native field defaults, `Fact.fromJsonString` |
| Compose schemas and index keys | `Schema.of`, `Schema.append`, `KeySpec.col`, `KeySpec.pair` |
| Keep published facts stable | `Table.immutable` prevents updates and deletes. `Table.contentAddressed` adds a unique digest for `Tx.intern`. |
| Validate relationships | `fk`, `fkOpt`, `fkMany`, `fkSelfMany`, `fkNatural` and `fkWhere` for a predicate over a child and an immutable parent |
| Read many keys | `Query.getMany` and `Query.getByMany` return one option per input, preserving order, duplicates and misses |
| Browse results | `afterId` for ID order, `pageAfter` for ascending keys with an ID tie-breaker |
| Track dependencies | `db.queryWithMask` and `World.runQueryWithMask` return the tables read by the executed branches |
| Run a view offline | `db.dumpWorld`, `World.saveJson`, `World.loadJson` and `World.runQuery` |

`where%` translates supported direct projections to SQL. Use `filter` for arbitrary Lean logic. The planner retains residual filtering in Lean and can count fully projected predicates without decoding rows. `requireIndex` checks declared index prefixes at compile time. It cannot predict a database optimizer's choice of plan. Custom ordering and residual filtering can require scanning the full candidate set.

For a multi-table change, put both tables in one schema and use one `db.tx`. PostgreSQL can retry a serializable transaction after a conflict. Keep external effects outside the transaction. Independent databases have separate commit boundaries. Commit notifications and read masks help refresh views. Use durable rows for work that must survive a missed notification.

## Examples and tests

- [Quality](examples/Quality.lean) uses proof fields, bounded values and indexed joins.
- [Billing](examples/Billing.lean) models ledger entries and atomic admission.
- [Jobs](examples/Jobs.lean) stores recursive expressions and claims work.
- [Contacts](examples/Contacts.lean) composes graph queries and residual predicates.

Run `./scripts/release_check.sh --local` for the local checks. [Release qualification](RELEASING.md) describes how to exercise PostgreSQL and TLS.

[MIT license](LICENSE)
