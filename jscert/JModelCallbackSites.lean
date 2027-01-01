import JModelFiles
import FlowFrameFile
import FlowClassInheritedFile
import FlowTypedArrayInheritanceFile

/-!
Each callback enters a concrete closure or inherited property lookup.
The selected mode fixes the frame. Typed array constructors preserve
the sequence of receiver checks for each selected element kind.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem frame_calls :
    FrameScripts.Pass mode src ↔
      ∃ a b, Accepted sys s (FrameScan.lexCut a b) FrameScripts.parse mode src
        (fun ss => ss ≠ [] ∧ FrameComposition.Completes mode ss) := by
  rw [← FrameComposition.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem typed_inheritance :
    TypedArrayInheritance.Pass mode src ↔
      ∃ a b, Accepted sys s (AccessorScan.lexCut a b) TypedArrayInheritance.parse mode src
        TypedArrayInheritanceComposition.File := by
  rw [← TypedArrayInheritanceComposition.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem inherited_visit :
    InheritedScripts.Pass mode src ↔
      Accepted sys s InheritedScripts.lexAll InheritedScripts.parse mode src
        InheritedScripts.InheritFlow.Checked := by
  rw [accepted_iff, ← InheritedScripts.InheritFlow.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
