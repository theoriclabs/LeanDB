import LeanDb

/-! # Example 2: Billing — Ledger, `PosNat`, Sum Lifecycles, & Atomic Admission -/

namespace Examples.Billing

open LeanDb

inductive RunLifecycle where
  | queued
  | running (worker : String)
  | succeeded (exitCode : Int32)
  | failed (reason : String)
  deriving Repr, BEq, DecidableEq, Fact

structure Account where
  email : Ontology.Email
  org   : String
  deriving Repr, BEq, Fact

structure CreditEntry where
  accountId  : RowId Account
  deltaCents : Int
  memo       : String
  deriving Repr, BEq, Fact

structure Run where
  accountId : RowId Account
  gpuClass  : String
  costCents : PosNat
  status    : RunLifecycle
  deriving Repr, BEq, Fact

def accounts : Table Account :=
  (Table.create Account "accounts")
    |>.uniqueCol "email" (·.email)

def accountByEmail : UniqueHandle Account Ontology.Email :=
  accounts.handleOf "uq_email" (KeySpec.col "email" (·.email))

def ledger : Table CreditEntry :=
  (Table.create CreditEntry "credit_entries")
    |>.fk "accountId" (·.accountId) accounts

def runs : Table Run :=
  (Table.create Run "runs")
    |>.fk "accountId" (·.accountId) accounts
    |>.indexCol "gpuClass" (·.gpuClass)

abbrev ComputeSchema : Schema := Schema.of [accounts, ledger, runs]

/-- Indexed ledger view returning current available balance in cents. -/
def availableBalanceView : View ComputeSchema (RowId Account) Int := fun acctId =>
  (Query.fromTable ledger)
    |>.wherePred (where% (fun e => e.val.accountId == acctId))
    |>.requireIndex
    |>.sumInt (·.val.deltaCents)

/-- Atomically check balance, reserve credits, and admit a new GPU run (or reject cleanly). -/
def admitRun (acctId : RowId Account) (gpuClass : String) (cost : PosNat) :
    Tx ComputeSchema (Except String (Row Run)) := do
  let bal ← Tx.query (availableBalanceView acctId)
  if bal < Int.ofNat cost.val then
    return .error s!"insufficient balance: have {bal}, need {cost.val}"
  let _ ← Tx.insert! ledger { accountId := acctId, deltaCents := -Int.ofNat cost.val, memo := s!"reserve:{gpuClass}" }
  let run ← Tx.insert! runs { accountId := acctId, gpuClass, costCents := cost, status := .queued }
  return .ok run

end Examples.Billing
