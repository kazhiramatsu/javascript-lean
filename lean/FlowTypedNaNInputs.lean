import FlowKeyedValidNaN
import Test262TypedNaNCopyInputs
import FlowDataViewEvents

/-! Use the same arithmetic expressions and callback counters as
the Map and Set harness before packaging the primitive column. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.NaNFlow
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open Objects.DataViews (Encoding History Admits replay Bytes)
open Objects.TypedArrays (Witness Element)
open TypedArrayFamily (Factory Features floats)
open TypedNaNCopy (column count nan)
variable {e : Element} {f : Factory} {le half : Bool}
  {log : History} {a b : Witness} {s t : Bytes} {n i : Nat}

def inputs : Code Unit (List Datum) :=
  KeyedValidComposition.inputs.bind fun xs => .done (xs.map Datum.number)

def Seeded :=
  KeyedGate.Trace KeyedValidComposition.inputs () (List.replicate count Number.nan) () ∧
  Trace inputs () (column count) ()

theorem seeded_iff : Seeded ↔ TypedNaNCopy.Inputs := by
  rw [Seeded,KeyedValidComposition.inputs_iff,List.length_replicate]
  constructor
  · rintro ⟨⟨ns,_,checked⟩,run⟩
    obtain ⟨xs,⟨⟩,first,second⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp run)
    have same := (KeyedValidComposition.inputs_iff.mp (Flow.VM.execution_iff.mpr first)).1
    have eq := Option.some.inj (same.symm.trans ns)
    cases eq
    exact ⟨ns,checked,(Flow.Runs.done_iff.mp second).1.symm⟩
  · rintro ⟨ns,checked,col⟩
    refine ⟨⟨ns,rfl,checked⟩,Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr ?_)⟩
    rw [col]
    exact ⟨_,(),Flow.VM.execution_iff.mp (KeyedValidComposition.inputs_iff.mpr
      ⟨ns,by rw [List.length_replicate]; exact ⟨rfl,checked⟩⟩),.done⟩

end JsProof.Test262.NaNFlow
