import JModelFiles
import FlowClassCreateFile
import FlowClassLineageFile
import FlowPromiseFlowFile
import FlowAsyncPromiseInvokeFile
import FlowAsyncPromiseResolveFile
import FlowAsyncPromiseReactionFile
import FlowTemporalDurationOperandFile

/-!
Tie object creation and parent lookup to the evaluated program.
Promise callbacks preserve pending reactions and their observer context.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem object_creation :
    ObjectCreate.Pass mode src ↔
      Accepted sys s ObjectCreate.lexAll ObjectCreate.parse mode src
        (fun p => ∃ t, p.interesting = true ∧ ObjectCreate.CreateFlow.Executed p t) := by
  rw [← ObjectCreate.CreateFlow.pass_iff]
  exact execution

theorem object_parent :
    ObjectLineage.Pass mode src ↔
      Accepted sys s ObjectLineage.lexAll ObjectLineage.parse mode src
        (fun p => ∃ t, p.interesting = true ∧ ObjectLineage.LineageFlow.Executed p t) := by
  rw [← ObjectLineage.LineageFlow.pass_iff]
  exact execution

theorem promise_completion :
    PromiseFlow.Pass mode src ↔
      Accepted sys s PromiseFlow.lexAll PromiseFlow.parse mode src
        (fun p => ∃ t, PromiseFlowComposition.Trace p t) := by
  rw [← PromiseFlowComposition.pass_iff]
  exact execution

theorem async_invoke :
    AsyncPromiseInvoke.Pass mode src ↔
      Accepted sys s AsyncPromiseInvoke.lexAll AsyncPromiseInvoke.parse mode src
        (fun p => ∃ t, AsyncPromiseInvokeComposition.Trace p t) := by
  rw [← AsyncPromiseInvokeComposition.pass_iff]
  exact execution

theorem async_resolve {helpers} :
    AsyncPromiseResolve.Pass helpers mode src ↔
      Accepted sys s AsyncPromiseResolve.lexAll (AsyncPromiseResolve.parse helpers) mode src
        (fun p => ∃ t, AsyncPromiseResolveComposition.Trace p t) := by
  rw [← AsyncPromiseResolveComposition.pass_iff]
  exact execution

theorem async_reaction {helpers} :
    AsyncPromiseReaction.Pass helpers mode src ↔
      Accepted sys s AsyncPromiseReaction.lexAll (AsyncPromiseReaction.parse helpers) mode src
        (fun p => ∃ t, AsyncPromiseReactionComposition.Trace mode p t) := by
  rw [← AsyncPromiseReactionComposition.pass_iff]
  exact execution

theorem duration_operand {helper} :
    TemporalDurationOperand.Certified helper mode src ↔
      Accepted sys s TemporalDurationOperand.lexAll TemporalDurationOperand.parse mode src
        (TemporalDurationOperandComposition.File mode helper) := by
  rw [accepted_iff, ← TemporalDurationOperandComposition.certified_iff]
  exact ⟨fun p => p.1,TemporalDurationOperandComposition.certify⟩

end JsProof.JSCert.Registered.Files
