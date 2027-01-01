import JModelFiles
import FlowClassSpeciesEditFile
import FlowTypedIndexFile
import FlowTypedUpdateFile
import FlowTypedArrayDetachFile

/-!
Species edits preserve the calling realm and the sequence of writes.
Integer-indexed updates check the actual byte trace and the detach policy.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem species_edits {cross} :
    SpeciesEdits.Pass cross mode src ↔
      ∃ a b, Accepted sys s (AccessorScan.lexCut a b) (SpeciesEdits.parse cross) mode src
        (SpeciesEdits.EditFlow.Checked cross) := by
  rw [← SpeciesEdits.EditFlow.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem typed_index {detach} :
    TypedArrayIndex.Pass detach mode src ↔
      ∃ a b, Accepted sys s (TypedArrayResizeScan.lexCut a b) TypedArrayIndex.parse mode src
        (fun p => p.detach = detach ∧ TypedArrayIndexComposition.Verified p) := by
  rw [← TypedArrayIndexComposition.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem typed_update :
    TypedArrayUpdate.Pass mode src ↔
      ∃ a b, Accepted sys s (TypedArrayResizeScan.lexCut a b) TypedArrayUpdate.parse mode src
        TypedArrayUpdateComposition.Verified := by
  rw [← TypedArrayUpdateComposition.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem typed_detach :
    TypedArrayDetach.Pass mode src ↔
      ∃ a b, Accepted sys s (DataViewScan.lexCut a b) TypedArrayDetach.parse mode src
        TypedArrayDetachComposition.File := by
  rw [← TypedArrayDetachComposition.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

end JsProof.JSCert.Registered.Files
