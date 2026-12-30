import Test262TemporalConstructorEventsMap

/-!
The mapped array is consumed through the built-in value iterator.
Every observer appears in capture order. The last step must reach done
before the calendar argument is appended.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalConstructorEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open TemporalBagEvents.Read (binding empty array compare)
open TemporalTypes (Available Walk)
open TemporalBagEvents (State getLabel callLabel)
open TemporalDifferenceEvents (dummy)
open Objects.Iteration

def refs (xs : List Nat) : List V :=
  (captured 0 xs).map (fun row => .object row.1)

def indexed : Indexed.Ops Captures := Indexed.plain ⟨0,1⟩

def spread (xs : List Nat) : Option Unit := do
  let h ← mapped xs
  let (vs,_) ← Indexed.collect indexed 10 (Indexed.start h 9 .value)
  guard (decide (vs = refs xs))

def Spread (xs : List Nat) :=
  ∃ h t, Mapped xs h ∧
    Indexed.Collected indexed (Indexed.start h 9 .value) (refs xs) t

theorem spread_ok {xs u} (ok : spread xs = some u) : Spread xs := by
  obtain ⟨h,built,step⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨⟨vs,t⟩,collected,checked⟩ := Assign.bind_some_iff.mp step
  have eq : vs = refs xs := of_decide_eq_true (Resolution.guard_true checked)
  rw [eq] at collected
  exact ⟨h,t,mapped_ok built,(Indexed.collect_iff.mp collected).1⟩

end JsProof.Test262.TemporalConstructorEvents
