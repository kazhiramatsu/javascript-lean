import JModelFiles
import FlowClassArrayForwardFile
import FlowTypedCallbackFile
import FlowTypedCallbackThis
import FlowTypedOrdinaryFile
import FlowTypedCallbackExtra
import FlowTypedCallbackLengthFile

/-!
Function forwarding preserves the arguments object. Typed calls
retain the selected callback mode, receiver, byte order and the
distinction between a detached and an attached buffer.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem forwarded_array :
    ForwardScripts.Pass mode src ↔
      ∃ a b, Accepted sys s (FrameScan.lexCut a b) ForwardScripts.parse mode src
        (ForwardScripts.ForwardFlow.Checked mode) := by
  rw [← ForwardScripts.ForwardFlow.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem typed_ordinary {detach} :
    TypedArrayOrdinary.Pass detach mode src ↔
      ∃ a b, Accepted sys s (TypedArrayResizeScan.lexCut a b) TypedArrayOrdinary.parse mode src
        (fun p => p.detach = detach ∧ TypedArrayOrdinaryComposition.Verified p) := by
  rw [← TypedArrayOrdinaryComposition.pass_iff]
  refine exists_congr fun _ => exists_congr fun _ => ?_
  rw [accepted_iff]

theorem typed_callback :
    TypedCallback.Pass mode src ↔
      Accepted sys s TypedCallback.lexAll TypedCallback.parse mode src
        (fun p => TypedCallbackComposition.Passed p mode) := by
  rw [accepted_iff, ← TypedCallbackComposition.pass_iff]
  rfl

theorem typed_receiver :
    TypedCallbackThis.Pass mode src ↔
      Accepted sys s TypedCallbackThis.lexAll TypedCallbackThis.parse mode src
        (fun p => p.strict = mode ∧ TypedCallbackComposition.Passed p.task mode) := by
  rw [accepted_iff, ← TypedCallbackThisComposition.pass_iff]
  rfl

theorem typed_extras :
    TypedCallbackExtra.Pass mode src ↔
      Accepted sys s TypedCallbackExtra.lexAll TypedCallbackExtra.parse mode src
        (fun p => TypedCallbackExtraComposition.Passed p mode) := by
  rw [accepted_iff, ← TypedCallbackExtraComposition.pass_iff]
  rfl

theorem typed_length :
    TypedCallbackLength.Pass mode src ↔
      Accepted sys s TypedCallbackLength.lexAll TypedCallbackLength.parse mode src
        (fun p => TypedCallbackLengthComposition.Passed p mode) := by
  rw [accepted_iff, ← TypedCallbackLengthComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
