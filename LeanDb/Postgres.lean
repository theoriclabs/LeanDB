import LeanDb.Model
import LeanDb.Native.Schema
import LeanDb.Native.ViewElab
import LeanDb.Postgres.Interpreter
import LeanDb.Postgres.Listener
import LeanDb.Postgres.Migrate
import LeanDb.VersionedColumn

/-! PostgreSQL for `LeanDb.Model`. Reuse the schema and witness family generated
by `native_schema%`. Verify a database against `LeanDb.IsSchema.specs` before
running generalized model commands and queries on a connection or pool. -/
