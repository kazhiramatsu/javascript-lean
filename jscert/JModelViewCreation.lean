import JModelFiles
import FlowClassConcatFile
import FlowDataViewDirectFile
import FlowTypedSpeciesGateFile

/-!
Concatenation and view construction preserve the initial operands,
constructor lookup, partial updates and the final installation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem concat_schedule {compare} :
    ConcatScripts.Pass compare mode src ↔
      ∃ a b, Accepted sys s (ArrayLines.lexCut a b) ConcatScripts.parse mode src
        (fun ss => ss ≠ [] ∧ ConcatScripts.ConcatFlow.Checked compare ss) := by
  rw [← ConcatScripts.ConcatFlow.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem view_direct :
    DataViewDirect.Pass mode src ↔
      ∃ a b, Accepted sys s (DataViewNumericScan.lexCut a b) DataViewDirect.parse mode src
        DataViewDirectComposition.File := by
  rw [← DataViewDirectComposition.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem typed_species_gate :
    TypedSpeciesGate.Pass mode src ↔
      Accepted sys s TypedSpeciesGate.lexAll TypedSpeciesGate.parse mode src
        TypedSpeciesGateComposition.Passed := by
  rw [accepted_iff, ← TypedSpeciesGateComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
