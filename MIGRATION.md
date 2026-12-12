# Migrating to LeanDB 1.0

Version 1 is a breaking release. Pin existing applications to [v0.11.1](https://github.com/theoriclabs/LeanDB/releases/tag/v0.11.1) until their code and data have moved.

## Port the application

| 0.x surface | 1.0 approach |
| --- | --- |
| `LeanDb.Model`, native entity declarations, generated schema registries | Use `import LeanDb.Data` or `import LeanDb`. Derive `Fact` for your values. Define `Table V` values with explicit storage names and assemble a `Schema`. |
| Generated field and index declarations | Use `indexCol`, `uniqueCol`, `KeySpec.pair` and typed foreign keys. |
| `view%` and generated query structures | Write functions with result `Query S Out` or type `View S Input Out`. Compose `where%`, `on%` and ordinary Lean functions. |
| Mutable entity operations | Use `Tx.insert!`, `Tx.update!` with an expected revision, `Tx.deleteRow` and `db.tx`. Handle recoverable conflicts with `insertRow` or `updateRow`. |
| Partition and connection orchestration | Put tables requiring a shared commit in one schema. Use separate handles for independent stores. |
| Legacy hosting, CLI, HTTP and dashboard targets | These are outside the v1 library. Keep deployments using those targets pinned while porting their application layer. |

The bundled `LeanOntology` module exposes the primitives from `LeanDb.Scalars`. Remove competing modules with that import name before switching a dependent project.

## Move existing data

1. Stop writes and take a tested backup using the old version. Include committed WAL data. Keep the old executable, manifest and data together.
2. Export through the old application's typed readers. Preserve original IDs as explicit import keys, including references, revisions and provenance where required.
3. Create a fresh SQLite file or PostgreSQL database. Import parent rows first, record the new row IDs, then remap child references. Keep any rejected rows for review. Use `Tx.intern` only for intentionally immutable values.
4. Compare row counts, reference integrity, representative queries and application-level checksums. Switch consumers only after validation. Keep the old store intact for rollback and reconcile any new writes before reverting.

There is no automatic 0.x file or snapshot conversion. Never point the new application at the only copy of an old store.

## Evolve a v1 schema

Additive changes such as a defaulted field or a new index can be applied on writable open. Use an explicit typed `Migration` for breaking changes. Keep a rule's name versioned when changing a `fkWhere` predicate. A schema descriptor cannot distinguish arbitrary Lean function bodies. Rebuild projections explicitly when their computation changes.

Quiesce other users of the database during migration. On success, use the returned handle and reopen other connections. Older writers check a schema digest. Treat checksummed JSON snapshots as data for the exact schema that produced them. A checksum detects corruption and provides no authentication.
