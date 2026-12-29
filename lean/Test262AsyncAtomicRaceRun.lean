import Test262AsyncAtomicRaceFair

/-!
This classification establishes both a conditional successful run and a concrete counterexample for the same source. Acceptance does not imply universal success of the Test262 assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicRace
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
open AsyncAtomicAgent (Ledger message unit Reading Started)
open Async (Outcome)

structure Program where
  view : View
  count : Nat
  answer : Text
  deriving Lean.ToExpr, Repr

/-- A notify-count failure occurs before the report poll. If the
check is weakened to expect zero, there is no corresponding report. -/
def decideRoute (p : Program) (polls : Nat) (place : Place) : Option Outcome := do
  let (some n,t) := applySchedule (schedule polls place) clear none | none
  if n ≠ p.count then pure failed
  else do
    let [.send 1 1 text] := t.events | none
    pure (if text = p.answer then unit else failed)

structure Ready (p : Program) (polls : Nat) (place : Place) : Prop where
  calls : decideRoute p polls place = some unit
  notice : ∃ t, applySchedule (schedule polls place) clear none = (some p.count,t) ∧
    t.waiting 0 = [] ∧ t.events = [sent 1]
  fair : ∀ c : Clock 1, Serviced c →
    ∃ n, ∀ d, (c.phase (n+d)).messages = [p.answer] ∧
      (c.phase (n+d)).state.queue = [] ∧ (c.phase (n+d)).state.unhandled = []
  parent : ∀ ready, ∃ out, Delivered p.view ready out

structure Missed (p : Program) (polls : Nat) : Prop where
  calls : decideRoute p polls .missed = some failed
  stranded : ∃ t, applySchedule (schedule polls .missed) clear none = (some 0,t) ∧
    t.waiting 0 = [pending 1] ∧ t.events = []
  worker : waiting.lookup 1 = some (.pending [.resume]) ∧ waiting.queue = []
  parent : ∃ s out, Started p.view s ∧ Caught s out

def run (_strict : Bool) (p : Program) : Option Nat :=
  if p.count = 1 ∧ p.answer = notifiedText then some 4 else none

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  count : p.count = 1
  answer : p.answer = notifiedText
  tests : n = 4
  early : ∀ polls place, accepted place → Ready p polls place
  late : ∀ polls, Missed p polls
  memory : ∀ polls place little,
    ∃ t, AtomicAgent.Together p.view.format (p.view.data little) (p.view.counter little)
      (project p.view (schedule polls place)) zeros t ∧
      (p.view.data little).read t = 0 ∧ (p.view.counter little).read t = 1

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro ok
    rw [run] at ok
    split at ok
    next valid =>
      cases ok
      obtain ⟨count,answer⟩ := valid
      refine ⟨count,answer,rfl,?_,?_,fun j a little => physical _ little j a⟩
      · intro polls place timely
        obtain ⟨s,path,empty,jobs⟩ := notified polls place timely
        refine ⟨?_,⟨s,by rw [count]; exact path,empty,jobs⟩,?_,delivered _⟩
        · rw [decideRoute,path]
          dsimp only
          rw [count,ite_eq_right (fun bad => bad rfl),jobs,answer]
          rfl
        · rw [answer]
          exact single_report
      · intro polls
        obtain ⟨s,start⟩ := AsyncAtomicAgent.started p.view
        obtain ⟨out,handler⟩ := caught start
        obtain ⟨t,path,rest,jobs⟩ := lost polls
        refine ⟨?_,⟨t,path,rest,jobs⟩,⟨suspended.2.2.1,suspended.2.2.2.1⟩,s,out,start,handler⟩
        rw [decideRoute,path]
        dsimp only
        rw [count]
        rfl
    next => cases ok
  · intro ok
    rw [run,ite_eq_left ⟨ok.count,ok.answer⟩,ok.tests]

theorem Runs.success_iff (ok : Runs strict p n) (polls : Nat) (place : Place) :
    decideRoute p polls place = some unit ↔ accepted place := by
  constructor
  · intro success bad
    subst place
    rw [(ok.late polls).calls] at success
    cases success
  · exact fun earlier => (ok.early polls place earlier).calls

/-- A host acknowledgement after the worker reaches its first await
precedes the caller's first counter load. It excludes all unsuccessful
polls. Earlier registration than notification suffices more generally. -/
def Acknowledged (polls : Nat) (place : Place) := polls = 0 ∧ place = .beforeFirst

theorem Runs.ack (ok : Runs strict p n) (ack : Acknowledged polls place) :
    Ready p polls place := by
  obtain ⟨rfl,rfl⟩ := ack
  exact ok.early _ _ (by intro bad; cases bad)

theorem Runs.counterexample (ok : Runs strict p n) (little : Bool) :
    ∃ t, AtomicAgent.Together p.view.format (p.view.data little) (p.view.counter little)
      (project p.view (schedule 0 .missed)) zeros t ∧
      (p.view.data little).read t = 0 ∧ (p.view.counter little).read t = 1 ∧
      Missed p 0 := by
  obtain ⟨t,log,a,b⟩ := ok.memory 0 .missed little
  exact ⟨t,log,a,b,ok.late 0⟩

end JsProof.Test262.AsyncAtomicRace
