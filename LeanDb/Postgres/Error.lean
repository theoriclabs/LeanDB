import LeanDb.Core
import LeanDb.Typed.Fault

namespace LeanDb.Postgres

/-! # PostgreSQL error model and SQLSTATE classification

Structured fields from PostgreSQL `ErrorResponse` / `NoticeResponse` messages,
SQLSTATE classifiers (`23505`, `23503`, `23514`, `23502`, `40001`, `40P01`,
`55P03`, `25006`, `25P02`), and canonical projections onto `LeanDb.DbFault`
and `LeanDb.DbError`.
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

def PgErrorFields.isUniqueViolation (f : PgErrorFields) : Bool :=
  f.code == SqlState.uniqueViolation

def PgErrorFields.isForeignKeyViolation (f : PgErrorFields) : Bool :=
  f.code == SqlState.foreignKeyViolation

def PgErrorFields.isCheckViolation (f : PgErrorFields) : Bool :=
  f.code == SqlState.checkViolation

def PgErrorFields.isNotNullViolation (f : PgErrorFields) : Bool :=
  f.code == SqlState.notNullViolation

def PgErrorFields.isSerializationFailure (f : PgErrorFields) : Bool :=
  f.code == SqlState.serializationFailure

def PgErrorFields.isDeadlockDetected (f : PgErrorFields) : Bool :=
  f.code == SqlState.deadlockDetected

def PgErrorFields.isLockNotAvailable (f : PgErrorFields) : Bool :=
  f.code == SqlState.lockNotAvailable

def PgErrorFields.isReadOnlyTransaction (f : PgErrorFields) : Bool :=
  f.code == SqlState.readOnlySqlTransaction

def PgErrorFields.isInFailedTransaction (f : PgErrorFields) : Bool :=
  f.code == SqlState.inFailedSqlTransaction

def PgErrorFields.isAuthFailure (f : PgErrorFields) : Bool :=
  f.code.startsWith "28"

/-- True for transient concurrency/locking SQLSTATEs (`40001`, `40P01`, `55P03`). -/
def PgErrorFields.isRetryableLocking (f : PgErrorFields) : Bool :=
  f.isSerializationFailure || f.isDeadlockDetected || f.isLockNotAvailable

/-- Extract the constraint name for a `23505` unique violation. -/
def PgErrorFields.uniqueConstraint? (f : PgErrorFields) : Option String :=
  if f.isUniqueViolation then f.constraint else none

/-- Extract the constraint name for a `23503` foreign-key violation. -/
def PgErrorFields.fkConstraint? (f : PgErrorFields) : Option String :=
  if f.isForeignKeyViolation then f.constraint else none

/-- Extract the constraint name for a `23514` check violation. -/
def PgErrorFields.checkConstraint? (f : PgErrorFields) : Option String :=
  if f.isCheckViolation then f.constraint else none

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
  | .schemaMismatch expected actual => (LeanDb.DbError.schemaMismatch expected actual).message

instance : ToString PgError := ⟨PgError.message⟩

def PgError.fields? : PgError → Option PgErrorFields
  | .server f => some f
  | .auth _ f => f
  | _ => none

def PgError.sqlState? (e : PgError) : Option String :=
  e.fields?.map (·.code) |>.filter (!·.isEmpty)

def PgError.constraintName? (e : PgError) : Option String :=
  e.fields? >>= (·.constraint)

def PgError.tableName? (e : PgError) : Option String :=
  e.fields? >>= (·.table)

def PgError.columnName? (e : PgError) : Option String :=
  e.fields? >>= (·.column)

def PgError.isUniqueViolation (e : PgError) : Bool :=
  (e.fields?.map (·.isUniqueViolation)).getD false

def PgError.uniqueConstraint? (e : PgError) : Option String :=
  e.fields? >>= (·.uniqueConstraint?)

def PgError.isForeignKeyViolation (e : PgError) : Bool :=
  (e.fields?.map (·.isForeignKeyViolation)).getD false

def PgError.fkConstraint? (e : PgError) : Option String :=
  e.fields? >>= (·.fkConstraint?)

def PgError.isCheckViolation (e : PgError) : Bool :=
  (e.fields?.map (·.isCheckViolation)).getD false

def PgError.checkConstraint? (e : PgError) : Option String :=
  e.fields? >>= (·.checkConstraint?)

def PgError.isSerializationFailure (e : PgError) : Bool :=
  (e.fields?.map (·.isSerializationFailure)).getD false

def PgError.isDeadlockDetected (e : PgError) : Bool :=
  (e.fields?.map (·.isDeadlockDetected)).getD false

def PgError.isLockNotAvailable (e : PgError) : Bool :=
  (e.fields?.map (·.isLockNotAvailable)).getD false

def PgError.isRetryableLocking (e : PgError) : Bool :=
  (e.fields?.map (·.isRetryableLocking)).getD false

def PgError.isReadOnlyTransaction (e : PgError) : Bool :=
  (e.fields?.map (·.isReadOnlyTransaction)).getD false

def PgError.isAuthFailure : PgError → Bool
  | .auth _ _ => true
  | .server f => f.isAuthFailure
  | _ => false

/-- True when the underlying connection can no longer safely execute SQL. -/
def PgError.isFatalConnection : PgError → Bool
  | .transport _ | .protocol _ | .poisoned _ | .closed _ => true
  | .server f =>
      let severity := f.severityNonLocalized.getD f.severity
      f.code.startsWith "08" || severity == "FATAL" || severity == "PANIC"
  | .auth _ _ | .decode _ _ | .config _ | .schemaMismatch _ _ => false

/-- Map a `PgError` onto `LeanDb.DbFault`.
    `40001` / `40P01` / `55P03` become `.locking` (`DbFault.isRetryable = true`);
    decode failures become `.corruption`; everything else becomes `.io`. -/
def PgError.toDbFault : PgError → LeanDb.DbFault
  | .server f =>
      if f.isRetryableLocking then .locking f.render
      else .io f.render
  | .decode col m =>
      .corruption (if col.isEmpty then m else s!"{col}: {m}")
  | .poisoned m => .io s!"connection poisoned: {m}"
  | .schemaMismatch expected actual => .schemaMismatch expected actual
  | e => .io e.message

/-- Map a `PgError` onto `LeanDb.DbError` while preserving exact SQLSTATE
    classifications (`23505`, `23503`, `40001`/`40P01`/`55P03`, `25006`). -/
def PgError.toDbError : PgError → LeanDb.DbError
  | .server f =>
      if f.isUniqueViolation then
        .duplicate (f.table.getD "") (f.constraint.getD f.message)
      else if f.isForeignKeyViolation then
        .missingRef (f.table.getD "")
      else if f.isRetryableLocking then
        .busy f.render
      else if f.isReadOnlyTransaction then
        .readOnly f.message
      else
        .transport f.render
  | .decode col m => .decode "" col m
  | .poisoned m => .poisoned m
  | .schemaMismatch expected actual => .schemaMismatch expected actual
  | e => .transport e.message

end LeanDb.Postgres
