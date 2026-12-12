import LeanDb.Table

namespace LeanDb.Postgres

/-! # PostgreSQL error model and SQLSTATE classification

Structured fields from PostgreSQL `ErrorResponse` / `NoticeResponse` messages,
SQLSTATE classifiers (`23505`, `23503`, `23514`, `23502`, `40001`, `40P01`,
`55P03`, `25006`, `25P02`), and canonical projection onto `LeanDb.Data.DbError`.
-/

/-- Structured fields from a PostgreSQL `ErrorResponse` or `NoticeResponse`. -/
structure PgErrorFields where
  severity : String := ""
  severityNonLocalized : Option String := none
  code : String := ""
  message : String := ""
  detail : Option String := none
  hint : Option String := none
  position : Option String := none
  where_ : Option String := none
  schema : Option String := none
  table : Option String := none
  column : Option String := none
  dataType : Option String := none
  constraint : Option String := none
  deriving Repr, BEq, Inhabited

/-- Parse raw `(fieldTagByte, value)` pairs from the wire into `PgErrorFields`. -/
def PgErrorFields.ofPairs (pairs : Array (UInt8 × String)) : PgErrorFields :=
  pairs.foldl (init := {}) fun acc (tag, val) =>
    match tag.toNat with
    | 0x53 => { acc with severity := val }                  -- 'S'
    | 0x56 => { acc with severityNonLocalized := some val } -- 'V'
    | 0x43 => { acc with code := val }                      -- 'C'
    | 0x4D => { acc with message := val }                   -- 'M'
    | 0x44 => { acc with detail := some val }               -- 'D'
    | 0x48 => { acc with hint := some val }                 -- 'H'
    | 0x50 => { acc with position := some val }             -- 'P'
    | 0x57 => { acc with where_ := some val }               -- 'W'
    | 0x73 => { acc with schema := some val }               -- 's'
    | 0x74 => { acc with table := some val }                -- 't'
    | 0x63 => { acc with column := some val }               -- 'c'
    | 0x64 => { acc with dataType := some val }             -- 'd'
    | 0x6E => { acc with constraint := some val }           -- 'n'
    | _ => acc

/-- Human-readable summary of a PostgreSQL server error. -/
def PgErrorFields.render (f : PgErrorFields) : String :=
  let sev := f.severityNonLocalized.getD (if f.severity.isEmpty then "ERROR" else f.severity)
  let base := if f.code.isEmpty then s!"{sev}: {f.message}"
              else s!"{sev} ({f.code}): {f.message}"
  let withConstraint := match f.constraint with
    | some c => s!"{base} [constraint={c}]"
    | none => base
  match f.detail with
  | some d => s!"{withConstraint} — {d}"
  | none => withConstraint

instance : ToString PgErrorFields := ⟨PgErrorFields.render⟩

namespace SqlState
def uniqueViolation : String := "23505"
def foreignKeyViolation : String := "23503"
def checkViolation : String := "23514"
def notNullViolation : String := "23502"
def serializationFailure : String := "40001"
def deadlockDetected : String := "40P01"
def lockNotAvailable : String := "55P03"
def readOnlySqlTransaction : String := "25006"
def inFailedSqlTransaction : String := "25P02"
def invalidPassword : String := "28P01"
def invalidAuthSpec : String := "28000"
def queryCanceled : String := "57014"
end SqlState

def PgErrorFields.isUniqueViolation (f : PgErrorFields) : Bool := f.code == SqlState.uniqueViolation
def PgErrorFields.isForeignKeyViolation (f : PgErrorFields) : Bool := f.code == SqlState.foreignKeyViolation
def PgErrorFields.isReadOnlyTransaction (f : PgErrorFields) : Bool := f.code == SqlState.readOnlySqlTransaction
def PgErrorFields.isAuthFailure (f : PgErrorFields) : Bool := f.code.startsWith "28"
def PgErrorFields.isRetryableLocking (f : PgErrorFields) : Bool :=
  f.code == SqlState.serializationFailure || f.code == SqlState.deadlockDetected || f.code == SqlState.lockNotAvailable

/-- Errors produced by the PostgreSQL driver, wire protocol, and connection pool. -/
inductive PgError where
  /-- Server returned a PostgreSQL `ErrorResponse` with SQLSTATE and metadata. -/
  | server (fields : PgErrorFields)
  /-- Socket, DNS, EOF, or TLS policy refusal. -/
  | transport (message : String)
  /-- Authentication failure (SCRAM/MD5/cleartext rejection or server `28xxx`). -/
  | auth (message : String) (fields : Option PgErrorFields := none)
  /-- Malformed wire frame or unexpected protocol message. -/
  | protocol (message : String)
  /-- Failed to decode a PostgreSQL column value into its Lean type. -/
  | decode (column message : String)
  /-- A failed `ROLLBACK` / `ROLLBACK TO SAVEPOINT` left transaction state unknown. -/
  | poisoned (message : String)
  /-- Operation attempted on a closed connection or closed pool. -/
  | closed (message : String)
  /-- Invalid connection URL or pool configuration. -/
  | config (message : String)
  /-- The installed schema fingerprint differs from the compiled one. -/
  | schemaMismatch (expected actual : String)
  deriving Repr, BEq

def PgError.message : PgError → String
  | .server f => f.render
  | .transport m => s!"transport error: {m}"
  | .auth m _ => s!"authentication failed: {m}"
  | .protocol m => s!"protocol error: {m}"
  | .decode col m => if col.isEmpty then s!"decode error: {m}" else s!"decode error on {col}: {m}"
  | .poisoned m => s!"connection poisoned: {m}"
  | .closed m => s!"connection closed: {m}"
  | .config m => s!"configuration error: {m}"
  | .schemaMismatch expected actual => s!"schema mismatch: expected {expected}, actual {actual}"

instance : ToString PgError := ⟨PgError.message⟩

def PgError.fields? : PgError → Option PgErrorFields
  | .server f => some f
  | .auth _ f => f
  | _ => none

/-- True when the underlying connection can no longer safely execute SQL. -/
def PgError.isFatalConnection : PgError → Bool
  | .transport _ | .protocol _ | .poisoned _ | .closed _ => true
  | .server f =>
      let severity := f.severityNonLocalized.getD f.severity
      f.code.startsWith "08" || severity == "FATAL" || severity == "PANIC"
  | .auth _ _ | .decode _ _ | .config _ | .schemaMismatch _ _ => false

/-- Map a `PgError` onto `LeanDb.DbError` while preserving exact SQLSTATE
    classifications (`23505`, `23503`, `40001`/`40P01`/`55P03`, `25006`). -/
def PgError.toDbError : PgError → LeanDb.DbError
  | .server f =>
      if f.isUniqueViolation then
        .uniqueViolation { table := f.table.getD "", constraint := f.constraint.getD "unique", detail := f.message }
      else if f.isForeignKeyViolation then
        .foreignKeyViolation (f.table.getD "") (f.column.getD "") "" f.message
      else if f.isReadOnlyTransaction then
        .readOnly f.message
      else
        .backend f.code f.render
  | .decode col m => .decodeError "" { code := "pg.decode", path := if col.isEmpty then [] else [col], detail := m }
  | .poisoned m => .backend "pg.poisoned" m
  | .schemaMismatch expected actual => .migrationRequired #[s!"schema mismatch: expected {expected}, actual {actual}"]
  | .closed _ => .closed
  | e => .backend "pg" e.message

end LeanDb.Postgres
