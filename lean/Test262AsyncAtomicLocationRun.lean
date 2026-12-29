import Test262AsyncAtomicLocationMachine

/-!
A completed branch summary compares each observed dispatch to the assertion in the original script. The readiness check alone never proves that both waiters were enrolled.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncAtomicLocation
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
open AsyncAtomicRace (Clock Serviced Polling Repeated First clear pending sent failed Caught)
open AsyncAtomicPair (Agent expected second counters)
open AtomicWaitGate (Layout)

open AsyncAtomicAgent (adoption adopt pop popped queue forward report present resuming
  read FinishedJobs Pair)
open AsyncAtomicPair (Reading Started)

structure Program where
  view : View
  gap1 : Nat
  gap3 : Nat
  right : Nat
  first : Text
  left : Nat
  second : Text
  deriving Lean.ToExpr, Repr

def Program.checks (p : Program) : List Nat := [p.gap1,p.gap3,p.right,p.left]
def Program.answers (p : Program) : List Text := [p.first,p.second]

def route (p : Program) (plan : Plan) : Option Branch := do
  let front := before p.view plan
  if front.first ≠ p.gap1 ∨ front.second ≠ p.gap3 then none
  else if front.third ≠ p.right then some .missB
  else do
    let [.send 2 1 x] := front.state.events | none
    if x ≠ p.first then none else do
      let (n,t) ← resume p.view plan front.state x
      if n ≠ p.left then some .missA else do
        let [.send 2 1 _,.send 1 1 y] := t.events | none
        if y = p.second then some .passed else none

def run (_strict : Bool) (p : Program) : Option Nat :=
  if p.checks = Branch.passed.counts ∧ p.answers = [notifiedText,notifiedText] then
    some 8 else none

structure Runs (_strict : Bool) (p : Program) (n : Nat) : Prop where
  calls : n = 8
  numbers : p.checks = Branch.passed.counts
  texts : p.answers = [notifiedText,notifiedText]
  branches : ∀ plan, route p plan = some plan.branch

def canonical (v : View) : Program := ⟨v,0,0,1,notifiedText,1,notifiedText⟩

theorem canonical_iff {p : Program} :
    (p.checks = Branch.passed.counts ∧ p.answers = [notifiedText,notifiedText]) ↔
    p = canonical p.view := by
  constructor
  · cases p with
    | mk v a b c d e f =>
      rintro ⟨h,j⟩
      change [a,b,c,e] = [0,0,1,1] at h
      change [d,f] = [notifiedText,notifiedText] at j
      cases h; cases j
      rfl
  · intro h
    exact ⟨congrArg Program.checks h,congrArg Program.answers h⟩

theorem routed (v : View) (plan : Plan) :
    route (canonical v) plan = some plan.branch := by
  obtain ⟨one,three,two,tail⟩ := first_checks v plan
  rw [route]
  dsimp only [canonical]
  rw [one,three,two]
  cases ready : plan.right with
  | false =>
    rw [Plan.branch,ready]
    rfl
  | true =>
    obtain ⟨t,next,frame⟩ := after_report v plan ready
    have jobs := tail.emitted
    rw [ready] at jobs
    rw [jobs]
    change (do
      let (n,t) ← resume v plan (before v plan).state notifiedText
      if n ≠ 1 then some .missA else do
        let [.send 2 1 _,.send 1 1 y] := t.events | none
        if y = notifiedText then some .passed else none) = some plan.branch
    rw [next]
    have last := frame.emitted
    cases done : plan.left.timely
    · rw [Plan.branch,ready,done]
      rfl
    · rw [done] at last
      rw [Plan.branch,ready,done]
      change (match t.events with
        | [.send 2 1 _,.send 1 1 y] => if y = notifiedText then some .passed else none
        | _ => none) = some Branch.passed
      rw [last]
      rfl

theorem run_iff : run strict p = some n ↔ Runs strict p n := by
  constructor
  · intro result
    rw [run] at result
    split at result
    next valid =>
      cases result
      refine ⟨rfl,valid.1,valid.2,fun plan => ?_⟩
      rw [canonical_iff.mp valid]
      exact routed _ _
    next => cases result
  · intro ok
    rw [run,ite_eq_left ⟨ok.numbers,ok.texts⟩,ok.calls]

theorem Runs.accepts (ok : Runs strict p n) (plan : Plan) :
    route p plan = some .passed ↔ plan.right = true ∧ plan.left.timely = true := by
  rw [ok.branches,Option.some.injEq,timely_iff]

end JsProof.Test262.AsyncAtomicLocation
