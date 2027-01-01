import JModelFiles
import FlowClassRangeFile
import FlowClassArrayFile
import FlowTypedCtorBufferFile

/-!
Range edits retain partial updates when an action throws. The typed
constructor keeps the input buffer selected by its script. The host
detach policy is enabled only in the dedicated profile.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem range_edit {compare} :
    RangeScripts.Pass compare mode src ↔
      ∃ a b, Accepted sys s (ArrayScan.lexCut a b) RangeScripts.parse mode src
        (fun ss => ss ≠ [] ∧ RangeScripts.RangeFlow.Checked compare ss) := by
  rw [← RangeScripts.RangeFlow.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem typed_detachment :
    TypedCtorDetach.Pass mode src ↔
      Accepted sys s TypedCtorBuffer.lexAll TypedCtorBuffer.parse mode src
        (TypedCtorBufferComposition.File true) := by
  rw [accepted_iff,← TypedCtorBufferComposition.detach_iff]
  rfl

theorem array_attempt :
    ArrayScripts.Pass mode src ↔
      Accepted sys s ArrayScripts.lexAll ArrayScripts.parse mode src
        (fun ss => ss ≠ [] ∧ ArrayScripts.ArrayFlow.Checked ss) := by
  rw [accepted_iff, ← ArrayScripts.ArrayFlow.pass_iff]
  rfl

theorem typed_buffer :
    TypedCtorBuffer.Pass mode src ↔
      Accepted sys s TypedCtorBuffer.lexAll TypedCtorBuffer.parse mode src
        (TypedCtorBufferComposition.File false) := by
  rw [accepted_iff, ← TypedCtorBufferComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
