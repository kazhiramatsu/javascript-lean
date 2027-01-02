import FlowTypedSequenceGrid

/-! Direct helper calls execute a single finite constructor loop.
The output list pairs each kind with its own completed state. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSequencePlans
open Flow.Linear (Code machine expansion isolate isolate_iff)
open Flow.TypedSequence (Port Models tick drive bounded_iff exact_static)
open Flow (Runs)
open Flow.Events (compile)
open DataViewFlow (Trace)
open Objects.TypedArrays.Static (End Ops Context)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory)
variable {A B S : Type} {xs : List A} {op : A → Code Unit B} {expected : A → B}
variable {kinds : List Element} {step : Nat → Element → Code Unit B}
  {answer : Element → B} {side good : Element → Prop}

def Loop (step : Nat → Element → Code Unit B) (answer : Element → B)
    (side : Element → Prop) (kinds : List Element) :=
  Eventually (fun n => Trace (compile (retain (step n)) kinds) ()
    (kinds.map fun e => (e,answer e)) ()) ∧ ∀ e ∈ kinds, side e

theorem loop_iff (one : ∀ e,
    (Eventually (fun n => Trace (step n e) () (answer e) ()) ∧ side e) ↔ good e) :
    Loop step answer side kinds ↔ TypedArrayFamily.Visits good kinds := by
  rw [Loop,batch_bound,TypedArrayFamily.visits_iff]
  constructor
  · rintro ⟨body,more⟩ e mem
    exact (one e).mp ⟨(eventual_iff (fun _ => retain_iff)).mp (body e mem),more e mem⟩
  · intro all
    exact ⟨fun e mem => (eventual_iff (fun _ => retain_iff)).mpr ((one e).mpr (all e mem)).1,
      fun e mem => ((one e).mpr (all e mem)).2⟩

end JsProof.Test262.TypedSequencePlans
