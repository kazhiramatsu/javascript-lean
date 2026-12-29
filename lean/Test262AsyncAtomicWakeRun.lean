import Test262AsyncAtomicWakeSchedule

/-!
From the source's assertions derive the exact success criterion under a completed timer and serviced jobs. A stalled timer has a separate, still pending state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicWake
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

open AtomicImmediate (Answer)
open AsyncAtomicAgent (present resuming queue)
open AsyncAtomicFast (Active newlyStarted BeforeSend)
open AsyncAtomicRace (waiting)


structure Program where
  view : View
  op : Action
  answer : Text
  count : Nat
  deriving Lean.ToExpr, Repr

def decideRoute (p : Program) (r : Sample) (place : Place) : Option Branch := do
  let enough ← r.lapse
  if !enough then pure .tooShort
  else if (status p.op place).string ≠ p.answer then pure .wrongStatus
  else if p.count = 0 then pure .passed else none

def branch (r : Sample) (a : Answer) : Branch :=
  if (NumberText.canonical r.duration).ge limit then
    if a = .timed then .passed else .wrongStatus
  else .tooShort

theorem branch_iff (ok : Measured c r) (a : Answer) :
    branch r a = .passed ↔ r.lapse = some true ∧ a = .timed := by
  rw [ok.compare,branch]
  cases (NumberText.canonical r.duration).ge limit <;> cases a <;> decide

theorem classify {p : Program} (count : p.count = 0) (expected : p.answer = expired)
    (ok : Measured c r) (place : Place) :
    decideRoute p r place = some (branch r (status p.op place)) := by
  rw [decideRoute,ok.compare,branch,expected,count]
  cases (NumberText.canonical r.duration).ge limit <;> cases status p.op place <;> rfl

/-- Both mailboxes, both agents, and the shared memory projection refer
to the same result. The final notify is conditional on reaching its call. -/
structure Observed (p : Program) (c : Clock) (r : Sample) (place : Place) (little : Bool)
    (first second : Bool) (i j : Nat) (e : Branch) : Prop where
  control : decideRoute p r place = some e
  wait : ∃ t, Follows p.view little p.op place (fresh zeros) t ∧
    (e = .passed → (AtomicNotify.notify 0 0 .unlimited t).1 = p.count ∧
      (AtomicNotify.notify 0 0 .unlimited t).2.events = t.events ∧
      (AtomicNotify.notify 0 0 .unlimited t).2.extra = t.extra)
  memory : ∃ data, Causal p.view p.op place little
    (traffic r (status p.op place) e first second i j) data
  worker : ∃ out, Worker c r (status p.op place) out
  delivery : AtomicAgent.Steps (AtomicAgent.initial (reports r (status p.op place)))
    (traffic r (status p.op place) e first second i j) (finish r (status p.op place) e)
  parent : ∃ out, Parent p.view r (status p.op place) e first second out

def run (_strict : Bool) (p : Program) : Option Nat :=
  if p.count = 0 ∧ p.answer = expired then some 5 else none

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  count : p.count = 0
  expected : p.answer = expired
  tests : n = 5
  paths : ∀ c r, Measured c r → ∀ place little first second i j,
    Observed p c r place little first second i j (branch r (status p.op place))
  stalled : ∀ little, ∃ t, issue p.view little p.op (submit (fresh zeros)) t ∧
    t.waiting 0 = [sleeper 1 1] ∧ t.events = [] ∧
    (p.view.data little).read t.extra = bytesAfter p.view p.op

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro ok
    rw [run] at ok
    split at ok
    next valid =>
      cases ok
      obtain ⟨count,answer⟩ := valid
      refine ⟨count,answer,rfl,?_,?_⟩
      · intro c r timing place little first second i j
        obtain ⟨t,trace⟩ := follow p.view little p.op place (fresh zeros) rfl
          (by cases p.view <;> cases little <;> rfl)
        exact ⟨classify count answer timing place,⟨t,trace,fun _ => by rw [count]; exact trace.notify⟩,
          causal ..,worker timing _,sent ..,parent ..⟩
      · intro little
        exact populated p.view little p.op (fresh zeros) 0 rfl
          (by cases p.view <;> cases little <;> rfl)
    next => cases ok
  · intro ok
    rw [run,ite_eq_left ⟨ok.count,ok.expected⟩,ok.tests]

theorem Runs.success_iff (ok : Runs strict p n) (timing : Measured c r) (place : Place) :
    decideRoute p r place = some .passed ↔ r.lapse = some true ∧
      ¬ (place = .beforeWait ∧ p.op ≠ none ∧ p.op ≠ some .band) := by
  rw [classify ok.count ok.expected timing place,Option.some.injEq,branch_iff timing,timeout_iff]

end JsProof.Test262.AsyncAtomicWake
