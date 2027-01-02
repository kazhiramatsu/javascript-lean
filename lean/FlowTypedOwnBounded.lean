import FlowTypedOwnDirect
import FlowTypedSequenceBatch

/-! One common step bound suffices for a direct roster of finite
constructor or iterator executions. Each completed callback contributes
its actual constructor kind to the ordered log. -/
set_option Elab.async false
set_option autoImplicit false
namespace JsProof.Test262.TypedOwnComposition
open Objects.TypedArrays (Element)
open TypedArrayFamily (Features Family Visits visits_iff)
open TypedArrayVisits (visit visit_iff)
open TypedSequencePlans (Eventually together eventual_iff)
open Flow.Linear (Code)
open DataViewFlow (Trace)

def Bounded (k : Family) (step : Nat → Element → Code Unit Unit) (side : Element → Prop) :=
  (∀ flags : Features, flags.direct = [.passthrough]) ∧
  ∀ half, let kinds := k.elements half
          Eventually (fun n => Trace (visit (step n) kinds) () kinds ()) ∧
            ∀ e ∈ kinds, side e

theorem bounded_iff {k : Family} {step : Nat → Element → Code Unit Unit}
    {side goal : Element → Prop}
    (one : ∀ e, (Eventually (fun n => Trace (step n e) () () ()) ∧ side e) ↔ goal e) :
    Bounded k step side ↔
      (∀ flags : Features, flags.direct = [.passthrough]) ∧
      ∀ half, Visits goal (k.elements half) := by
  refine and_congr Iff.rfl (forall_congr' fun half => ?_)
  have rows : Eventually (fun n => Trace (visit (step n) (k.elements half)) () (k.elements half) ())
      ↔ ∀ e ∈ k.elements half, Eventually (fun n => Trace (step n e) () () ()) :=
    (eventual_iff (fun _ => visit_iff.trans (and_iff_right rfl))).trans together
  constructor
  · rintro ⟨schedule,ok⟩
    exact visits_iff.mpr fun e m => (one e).mp ⟨rows.mp schedule e m,ok e m⟩
  · intro all
    have row := fun e m => (one e).mpr (visits_iff.mp all e m)
    exact ⟨rows.mpr (fun e m => (row _ m).1),fun e m => (row _ m).2⟩

end JsProof.Test262.TypedOwnComposition
