import FlowTypedArrayFactoryActions
import FlowLinearIsolate

/-!
The helper selection, size bound and exact final extent are distinct
requirements. A passthrough-only request still runs the original
factory selection and then overrides the backing plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayFactoryComposition
open Objects TypedArrays TypedArraySetup Flow.Linear
open TypedArrayFamily (Factory address)
open TypedArrayStates (Layout target targetId bufferId)
open DataViewFlow (Trace)
variable {q : Request} {kind : Element} {f : Factory} {x y : Extent}
  {xs ys : List Action} {w : Witness}


def accepted (q : Request) (f : Factory) :=
  f ≠ .immutable ∧ (q.selection = .buffers → f = .buffer ∨ tracks f = true)

def finish (q : Request) (kind : Element) (f : Factory) : Extent :=
  ⟨q.capacity kind,maximum (q.capacity kind) (q.chosen f)⟩

def setup (q : Request) (kind : Element) (f : Factory) : Code Unit Unit :=
  Flow.Linear.require (f ≠ .immutable) <|
  Flow.Linear.require (q.selection = .buffers → f = .buffer ∨ tracks f = true) <|
  Flow.Linear.require (q.capacity kind * 2 ≤ 65536) <|
  (isolate ⟨0,0⟩ (execute (plan (q.capacity kind) (q.chosen f)))).bind fun result =>
    Flow.Linear.require (result.2 = finish q kind f) (.done ())

theorem setup_iff :
    Trace (setup q kind f) () () () ↔ accepted q f ∧ q.capacity kind * 2 ≤ 65536 ∧
      perform (plan (q.capacity kind) (q.chosen f)) ⟨0,0⟩ = some (finish q kind f) := by
  rw [Trace,Flow.VM.execution_iff,setup,require_iff,require_iff,require_iff,
    Flow.Runs.bind_iff,accepted,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨⟨⟩,actual⟩,⟨⟩,first,last⟩
    have same : actual = finish q kind f := (require_iff.mp last).1
    cases same
    exact execute_iff.mp (Flow.VM.execution_iff.mpr (isolate_iff.mp first).1)
  · intro made
    exact ⟨((),finish q kind f),(),
      isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (execute_iff.mpr made),rfl⟩,
      require_iff.mpr ⟨rfl,.done⟩⟩

end JsProof.Test262.TypedArrayFactoryComposition
