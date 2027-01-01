import JModelFiles
import FlowDataViewReflectFile
import FlowDataViewResizeFile
import FlowTypedSpeciesDefaultFile
import FlowTypedSpeciesInheritedFile
import FlowClassShadowFile

/-!
Cross-check construction hooks, storage changes and species fallback
against the original lexical, mode and helper requirements.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem view_reflect {host} :
    DataViewConstruct.Pass host mode src ↔
      ∃ a b, Accepted sys s (DataViewScan.lexCut a b) DataViewConstruct.parse mode src
        (fun p => p.host = host ∧ DataViewReflectComposition.File p) := by
  rw [← DataViewReflectComposition.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem view_resize :
    DataViewResize.Pass mode src ↔
      ∃ a b, Accepted sys s (DataViewScan.lexCut a b) DataViewResize.parse mode src
        DataViewResizeComposition.File := by
  rw [← DataViewResizeComposition.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem species_default :
    TypedSpeciesDefault.Pass mode src ↔
      Accepted sys s TypedSpeciesDefault.lexAll TypedSpeciesDefault.parse mode src
        TypedSpeciesDefaultComposition.Passed := by
  rw [accepted_iff, ← TypedSpeciesDefaultComposition.pass_iff]
  rfl

theorem species_inherited :
    TypedSpeciesInherited.Pass mode src ↔
      Accepted sys s TypedSpeciesInherited.lexAll TypedSpeciesInherited.parse mode src
        TypedSpeciesInheritedComposition.Passed := by
  rw [accepted_iff, ← TypedSpeciesInheritedComposition.pass_iff]
  rfl

theorem array_shadow :
    ArrayShadow.Pass mode src ↔
      Accepted sys s ArrayShadow.lexAll ArrayShadow.parse mode src
        (ArrayShadow.ShadowFlow.Checked mode) := by
  rw [accepted_iff, ← ArrayShadow.ShadowFlow.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
