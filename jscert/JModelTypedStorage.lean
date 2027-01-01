import JModelFiles
import FlowClassSpeciesFile
import FlowTypedUpdateDetachFile
import FlowTypedDeleteFile
import FlowTypedArrayResizeFile

/-!
Callbacks retain their result and receiver across species operations.
Typed edits use the chosen host flag, execution mode and resize decisions.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem species_calls {cross} :
    SpeciesScripts.Pass cross mode src ↔
      ∃ a b, Accepted sys s (AccessorScan.lexCut a b) (SpeciesScripts.parse cross) mode src
        (SpeciesScripts.SpeciesFlow.Checked cross) := by
  rw [← SpeciesScripts.SpeciesFlow.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem typed_detached_store :
    TypedArrayUpdateDetach.Pass mode src ↔
      ∃ a b, Accepted sys s (TypedArrayResizeScan.lexCut a b) TypedArrayUpdateDetach.parse mode src
        TypedArrayUpdateDetachComposition.Verified := by
  rw [← TypedArrayUpdateDetachComposition.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem typed_delete {host} :
    TypedArrayDelete.Pass host mode src ↔
      ∃ a b, Accepted sys s (TypedArrayResizeScan.lexCut a b) TypedArrayDelete.parse mode src
        (fun p => p.detach = host ∧ TypedArrayDeleteComposition.Verified mode p) := by
  rw [← TypedArrayDeleteComposition.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem typed_resize :
    TypedArrayResize.Pass mode src ↔
      ∃ a b, Accepted sys s (TypedArrayResizeScan.lexCut a b) TypedArrayResize.parse mode src
        TypedArrayResizeComposition.File := by
  rw [← TypedArrayResizeComposition.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

end JsProof.JSCert.Registered.Files
