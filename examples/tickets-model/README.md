# Tickets on `LeanDb.Model`

The canonical way to write a LeanDB domain (see
[docs/CANONICAL_SURFACES.md](../../docs/CANONICAL_SURFACES.md)): the tickets example on the
portable data model instead of the engine's `deriving LeanDb.Entity`.

- [TicketsModel/Domain.lean](TicketsModel/Domain.lean) imports only `LeanDb.Model`, so it
  compiles for the browser too. It declares the entities (`deriving Entity`), a unique
  email (`constraint User.byEmail : unique email`), and a ticket description that evolves
  (`deriving Versioned`): `v1` was plain text, `v2` adds acceptance criteria, and
  `StoredDescription.latest` maps every version forward.
- [TicketsModel/Programs.lean](TicketsModel/Programs.lean) defines `DB` and `Query` programs,
  generalized with `derive_requirements`.
- [TicketsModel/Schema.lean](TicketsModel/Schema.lean) derives the SQLite schema with
  `native_schema%`.

The tests run the same programs in memory and on SQLite and check that the two backends agree.
The scenario includes a ticket stored with a `v1` description, which still reads through
`latest`:

```bash
cd examples/tickets-model
lake build tickets_model_tests
.lake/build/bin/tickets_model_tests
```

This needs the root project's Lean toolchain. Lake uses the local LeanDB checkout.
