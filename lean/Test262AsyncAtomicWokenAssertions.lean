import Test262AsyncAtomicWokenWorker

/-!
The branch that throws depends first on the actual count, next on the reported clock, and finally on the status and second notification. Keep both status assertions from the repeated BigInt comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicWoken
open JsProof.Test262.Runtime (Tokens Lexeme)
open GeneratorMeta (ascii unpack repack)
open Values (Text Number Datum)
open AtomicAccess (Read)
open Objects.DataViews (Format Span Bytes zeros residue)
open AtomicCell (Scalar Step Reply Record Serial Transfer)
open AtomicAgent (View)
open AtomicImmediate (area fmt inspected)
open AtomicNotify (Effect Waiter)
open AsyncAtomicNotify (sleeper notifiedText)
open AsyncAtomicAgent (Ledger message unit)
open Async (Outcome)
open AtomicWaitGate (Layout)
open AsyncAtomicExpiry (expired)

open AsyncAtomicWake (Sample Clock Measured)
open AsyncAtomicRace (Place accepted schedule project sent pending clear)
open AsyncAtomicExpiry (fire signal expires)
open AsyncAtomicNotify (WaitState add)

open AsyncAtomicAgent (present resuming queue)
open AsyncAtomicRace (waiting)
open AtomicAgent (initial Steps Mail)
open AsyncAtomicWake (retry attempt)


structure Program where
  view : View
  first : Nat
  claims : List Text
  last : Nat
  deriving Repr, Lean.ToExpr

/-- The BigInt script checks the same binding twice. It consumes only
one status from the channel. -/
def observed (v : View) (answer : Text) : List Text :=
  if v.layout.big then [answer,answer] else [answer]

def probes (v : View) := if v.layout.big then 7 else 6

inductive Branch where
  | noMatch
  | deadline
  | done
  deriving Repr, Lean.ToExpr, DecidableEq

def Branch.outcome : Branch → Outcome
  | .noMatch => AsyncAtomicRace.failed
  | .deadline => .rejected (.testError 1)
  | .done => unit

def Branch.checks (v : View) : Branch → Nat
  | .noMatch => 3
  | .deadline => 4
  | .done => probes v

def classify (o : Order) (r : Sample) : Branch :=
  if o = .won then if under r then .done else .deadline else .noMatch

def route (p : Program) (r : Sample) (o : Order) : Option Branch := do
  let (count,t) ← resolve o clear
  if count ≠ p.first then pure .noMatch
  else do
    let prompt ← timely r
    if !prompt then pure .deadline
    else do
      guard (observed p.view o.status = p.claims)
      guard ((notify t).1 = p.last)
      pure .done

structure Admitted (p : Program) : Prop where
  full : p.view ≠ .short
  first : p.first = 1
  expected : p.claims = observed p.view notifiedText
  last : p.last = 0

theorem classified {p : Program} (tested : Admitted p) (ok : Measured c r)
    (o : Order) : route p r o = some (classify o r) := by
  obtain ⟨t,run⟩ := linear clear rfl o
  rw [route,run.did,tested.first]
  cases o with
  | early | expiredFirst => rfl
  | won =>
    change (do
      let prompt ← timely r
      if !prompt then pure Branch.deadline
      else do
        guard (observed p.view notifiedText = p.claims)
        guard ((notify t).1 = p.last)
        pure .done) = some (classify .won r)
    rw [compare ok,tested.expected,tested.last,run.stale.2.1,classify]
    cases under r with
    | false => rfl
    | true =>
      have same : guard (observed p.view notifiedText = observed p.view notifiedText) =
          some () := by rw [guard,ite_eq_left rfl]; rfl
      exact repack rfl (repack same rfl)

theorem success_iff {p : Program} (tested : Admitted p) (ok : Measured c r) (o : Order) :
    route p r o = some .done ↔ o = .won ∧ timely r = some true := by
  rw [classified tested ok,compare ok,classify]
  cases o <;> cases under r <;> decide

theorem failure_iff {p : Program} (tested : Admitted p) (ok : Measured c r) (o : Order) :
    (route p r o = some .noMatch ↔ o = .early ∨ o = .expiredFirst) ∧
    (route p r o = some .deadline ↔ o = .won ∧ timely r = some false) := by
  rw [classified tested ok,compare ok,classify]
  cases o <;> cases under r <;> decide

end JsProof.Test262.AsyncAtomicWoken
