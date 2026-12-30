import Test262IntlDateUpdateRead
import Test262IntlDateUpdateState
import ObjectIntlDateClipResult

/-!
Derive each range call from the heap after the edit. No comparison is imposed between the dates. A result typed as object here is a materialized parts array. The error conclusion uses the first call only.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateUpdate
open Values Objects


open IntlDateCollapse (Measured Range)
open Intl.DateUpdate (Sample Readings)
open Intl.DateClip (format Pattern typeOf Built expected)
open Intl.Options (ascii)
open Dates (Epoch World)

def index : End → ObjectId
  | .x => 16
  | .y => 17

def millis (s : Sample) : End → Int
  | .x => s.after
  | .y => s.y

def correct (parts : Bool) (l r : End) : Assertion := ⟨parts,ascii (expected parts),l,r⟩

def order (parts : Bool) :=
  [correct parts .x .y,correct parts .x .x,correct parts .y .y,correct parts .y .x]

def verify (p : Program) := decide (p.rows = order p.parts)

structure Observed (t : World Nat) (s : Sample) (a : Assertion) : Prop where
  range : Range a.parts t (index a.first) (index a.second) (millis s a.first) (millis s a.second)
  checked : ∀ (data : Pattern),
    let z := format data a.parts (millis s a.first,some (millis s a.second))
    Built z ∧ a.expected = ascii (typeOf z)

inductive Runs (t : World Nat) (s : Sample) : List Assertion → Prop where
  | empty : Runs t s []
  | next : Observed t s a → Runs t s rest → Runs t s (a::rest)

theorem observed {s : Sample} (ok : Readings s) (valid : (Epoch.finite s.after).Valid)
    (parts : Bool) (l r : End) : Observed (finish parts s) s (correct parts l r) := by
  have both := changed valid parts
  have endpoints (k) : (Epoch.finite (millis s k)).Valid ∧
      Measured (finish parts s) (index k) (millis s k) := by
    cases k with
    | x => exact ⟨valid,both.first⟩
    | y => exact ⟨ok.yValid,both.second⟩
  refine ⟨IntlDateCollapse.range parts (endpoints l).1 (endpoints r).1
    (endpoints l).2 (endpoints r).2,?_⟩
  intro data
  have answer := Intl.DateClip.built data parts (millis s l,some (millis s r))
  exact ⟨answer.1,congrArg ascii answer.2.symm⟩

structure Passed (p : Program) : Prop where
  formatter : ∀ s proto, IntlDateZoned.Dispatched s proto
  order : p.rows = IntlDateUpdate.order p.parts
  state : ∀ s, Readings s → Initial p.parts s
  valid : ∀ s, Readings s → (Epoch.finite s.after).Valid →
    Runs (finish p.parts s) s p.rows
  clipped : ∀ s, Readings s → ¬ (Epoch.finite s.after).Valid → Failed p.parts s

theorem verified {p} (ok : verify p = true) : Passed p := by
  have h : p.rows = order p.parts := of_decide_eq_true ok
  refine ⟨IntlDateZoned.dispatched,h,fun _ good => initial good _,?_,fun _ _ bad => failed bad _⟩
  intro s admissible valid
  rw [h]
  have prove := observed admissible valid p.parts
  exact .next (prove .x .y) (.next (prove .x .x) (.next (prove .y .y) (.next (prove .y .x) .empty)))

theorem complete {p} : verify p = true ↔ Passed p :=
  ⟨verified,fun proof => decide_eq_true proof.order⟩

end JsProof.Test262.IntlDateUpdate
