import FlowTypedSequenceConstruct
import FlowTypedSequenceBatch

/-! Object-source construction can be run at every sufficiently
large frame bound. This permits one shared budget across a complete
roster without fixing any bound in the source interpretation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedSequencePlans
open Flow.TypedSequence (Port Models construct construct_iff Constructed)
open Flow.TypedSequence (enter_iff bounded_iff exact_input)
open Objects (Heap)
open Objects.TypedArrays
open Objects.TypedArrays.Static (End)
open DataViewFlow (Trace)
variable {S : Type} {input : ObjectInput.Ops S} {e : Element} {port : Port S}
  {q : ObjectInput.Request} {s : Heap S} {out : End S}

def objectCall (port : Port S) (input : ObjectInput.Ops S) (e : Element)
    (q : ObjectInput.Request) (s : Heap S) (n : Nat) :=
  Flow.Linear.isolate (W:=Unit) s (construct port input e q n)

theorem object_iff (ok : Models port (ObjectInput.shared input)) :
    Eventually (fun n => Trace (objectCall port input e q s n) () (finish out) ()) ↔
      Constructed port input e q s out := by
  constructor
  · rintro ⟨n,rows⟩
    have one := Flow.VM.execution_iff.mp (rows n (Nat.le_refl n))
    exact ⟨n,Flow.VM.execution_iff.mpr (Flow.Linear.isolate_iff.mp one).1⟩
  · intro done
    obtain ⟨id,t,entered,ran⟩ := (construct_iff ok).mp done
    obtain ⟨k,more⟩ := ran.complete
    refine ⟨k,fun n le => Flow.VM.execution_iff.mpr (Flow.Linear.isolate_iff.mpr ⟨?_,rfl⟩)⟩
    rw [construct,Flow.Runs.bind_iff]
    exact ⟨id,t,enter_iff.mpr entered,Flow.VM.execution_iff.mp
      ((bounded_iff (exact_input ok e id)).mpr (more n le))⟩

end JsProof.Test262.TypedSequencePlans
