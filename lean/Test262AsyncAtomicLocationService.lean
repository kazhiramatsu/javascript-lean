import Test262AsyncAtomicLocationJobs

/-!
Separate the necessary progress assumptions by branch. If the first target is missing, the rejection is observable without either worker running a reaction. A second miss only needs service of B. Two successful requests require both.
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

/-- Local time starts at dispatch, separately for each owning worker.
A's clock is observed only after the awaited report from B. -/
structure Progress where
  right : Clock 2
  left : Clock 1
  first : Polling
  second : Polling

def Progress.repeated (p : Progress) := Repeated p.first ∧ Repeated p.second

def Branch.needs (e : Branch) (p : Progress) : Prop :=
  match e with
  | .missB => True
  | .missA => Serviced p.right
  | .passed => Serviced p.right ∧ Serviced p.left

inductive Arrives (p : Progress) : Branch → Nat → Nat → Prop where
  | immediately : Arrives p .missB 0 0
  | first : First p.right p.first i → Arrives p .missA i 0
  | both : First p.right p.first i → First p.left p.second j → Arrives p .passed i j

theorem First.serviced {c : Clock agent} (ok : AsyncAtomicRace.First c r i) : Serviced c :=
  (AsyncAtomicRace.completion_iff _).mp ⟨_,ok.hit⟩

theorem Arrives.required (ok : Arrives p e i j) : e.needs p := by
  cases ok with
  | immediately => exact True.intro
  | first got => exact First.serviced got
  | both one two => exact ⟨First.serviced one,First.serviced two⟩

theorem Arrives.unique (ok : Arrives p e i j) (other : Arrives p e u w) : i = u ∧ j = w := by
  cases ok with
  | immediately => cases other; exact ⟨rfl,rfl⟩
  | first f =>
    cases other with
    | first g => exact ⟨f.unique g,rfl⟩
  | both f g =>
    cases other with
    | both k h => exact ⟨f.unique k,g.unique h⟩

theorem arrived (p : Progress) (again : p.repeated) (e : Branch) (work : e.needs p) :
    ∃ i j, Arrives p e i j := by
  cases e with
  | missB => exact ⟨0,0,.immediately⟩
  | missA =>
    obtain ⟨i,first⟩ := AsyncAtomicRace.received _ _ work again.1
    exact ⟨i,0,.first first⟩
  | passed =>
    obtain ⟨i,first⟩ := AsyncAtomicRace.received _ _ work.1 again.1
    obtain ⟨j,second⟩ := AsyncAtomicRace.received _ _ work.2 again.2
    exact ⟨i,j,.both first second⟩

theorem published {c : Clock agent} (ok : First c r i) :
    (c.phase (r.poll i)).messages = [notifiedText] ∧
    (c.phase (r.poll i)).state.queue = [] ∧ (c.phase (r.poll i)).state.unhandled = [] := by
  rw [ok.hit]
  exact ⟨rfl,rfl,rfl⟩

theorem Arrives.beforeA {p : Plan} (ok : Arrives cs p.branch i j) (got : p.right = true) :
    First cs.right cs.first i := by
  unfold Plan.branch at ok
  rw [got,ite_eq_left rfl] at ok
  cases side : p.left.timely <;> rw [side] at ok
  · change Arrives cs .missA i j at ok
    cases ok with | first seen => exact seen
  · change Arrives cs .passed i j at ok
    cases ok with | both seen _ => exact seen

theorem Arrives.resume {p : Plan} (ok : Arrives cs p.branch i j) (v : View) (got : p.right = true) :
    ∃ text t, (cs.right.phase (cs.first.poll i)).messages = [text] ∧
      AsyncAtomicLocation.resume v p (before v p).state text = some (flag p.left.timely,t) ∧
      Frame v t false false ([sent 2] ++ signal .a p.left.timely) := by
  obtain ⟨t,call,frame⟩ := after_report v p got
  exact ⟨notifiedText,t,(published (ok.beforeA got)).1,call,frame⟩

theorem Arrives.last (ok : Arrives cs .passed i j) :
    (cs.left.phase (cs.second.poll j)).messages = [notifiedText] := by
  cases ok with | both _ last => exact (published last).1

def fair : Progress :=
  ⟨AsyncAtomicRace.prompt 2,AsyncAtomicRace.prompt 1,
    AsyncAtomicRace.delayed,AsyncAtomicRace.delayed⟩

theorem possible (e : Branch) : fair.repeated ∧ e.needs fair := by
  refine ⟨⟨AsyncAtomicRace.retry.1,AsyncAtomicRace.retry.1⟩,?_⟩
  cases e with
  | missB => exact True.intro
  | missA => exact AsyncAtomicRace.possible _
  | passed => exact ⟨AsyncAtomicRace.possible _,AsyncAtomicRace.possible _⟩

end JsProof.Test262.AsyncAtomicLocation
