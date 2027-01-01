import JModelFiles
import FlowBinaryFile
import FlowAsyncDelegateFile
import FlowClassPropertyFile
import FlowClassComputedFile
import FlowAsyncPatternThrowFile
import FlowAsyncGenFile
import FlowAssignExprFile
import FlowAssignExprPrivate
import FlowAssignExprWrite
import FlowAssignExprAccess
import FlowAssignExprMissing

/-!
Preserve operator grammar derivations assembled from chunks and traces
for the very same program. Other profiles can reuse the open decoder.
The auxiliary mode, initial heap, constructor, scheduler and final state
are fixed by the profile, independently of the consumer of the proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

/-- The lexer and parser here are relations. The long-operand and
chunked declarations do not assume a common monolithic scan budget. -/
theorem operators :
    BinaryScript.Pass mode src ↔
    ∃ h b ts p, src = script mode (h ++ b) ∧ headerGrammar h = true ∧
      BinaryScript.Lex.Scanned false (bytes b) ts ∧ BinaryScript.Parsed mode ts p ∧
      p.any BinaryScript.Statement.assertion = true ∧ ∃ t, BinaryComposition.File mode p t := by
  rw [← BinaryComposition.pass_iff]
  refine exists_congr fun h => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => and_congr_right fun _ => ?_
  rw [headerOK_eq]
  rfl

theorem class_properties :
    Classes.WithProperties.Pass mode src ↔
      Accepted sys s Classes.lexAll Classes.WithProperties.parse mode src
        (fun p => p.statements ≠ [] ∧ ∃ n, Classes.PropertyFlow.Success p n) := by
  rw [accepted_iff, ← Classes.PropertyFlow.pass_iff]
  rfl

theorem class_computed :
    Classes.WithComputed.Pass mode src ↔
      Accepted sys s Classes.WithComputed.lexAll Classes.WithComputed.parse mode src
        (fun p => p.statements ≠ [] ∧ Classes.ComputedFlow.Success p) := by
  rw [accepted_iff, ← Classes.ComputedFlow.pass_iff]
  rfl

theorem compound :
    Compound.Pass mode src ↔
      Accepted sys s Compound.lexAll Compound.parse mode src CompoundComposition.Accepted := by
  rw [accepted_iff, ← CompoundComposition.pass_iff]
  rfl

theorem compound_private :
    CompoundPrivate.Pass mode src ↔
      Accepted sys s CompoundPrivate.lexAll CompoundPrivate.parse mode src
        (fun p => ∃ t, CompoundPrivateComposition.File p t) := by
  rw [← CompoundPrivateComposition.pass_iff]
  exact execution

theorem compound_write :
    CompoundWrite.Pass mode src ↔
      mode = true ∧ Accepted sys s CompoundWrite.lexAll CompoundWrite.parse mode src
        (fun p => ∃ t, CompoundWriteComposition.File p t) := by
  rw [← CompoundWriteComposition.pass_iff]
  exact and_congr_right fun _ => execution

theorem compound_access :
    CompoundAccess.Pass mode src ↔
      Accepted sys s CompoundAccess.lexAll CompoundAccess.parse mode src
        (fun p => ∃ t, CompoundAccessComposition.File mode p t) := by
  rw [← CompoundAccessComposition.pass_iff]
  exact execution

theorem compound_missing :
    CompoundMissing.Pass mode src ↔
      Accepted sys s CompoundMissing.lexAll CompoundMissing.parse mode src
        (fun p => ∃ t, CompoundMissingComposition.File mode p t) := by
  rw [accepted_iff, ← CompoundMissingComposition.pass_iff]
  rfl

theorem async_delegate :
    AsyncDelegate.Pass mode src ↔
      Accepted sys s AsyncDelegate.lexAll AsyncDelegate.parse mode src
        AsyncDelegateComposition.Success := by
  rw [accepted_iff, ← AsyncDelegateComposition.pass_iff]
  rfl

theorem generator_failure :
    AsyncPatternThrow.Pass mode src ↔
      Accepted sys s AsyncPatternThrow.lexAll AsyncPatternThrow.parse mode src
        AsyncPatternThrowComposition.Success := by
  rw [accepted_iff, ← AsyncPatternThrowComposition.pass_iff]
  rfl

theorem async_gen :
    AsyncGen.Pass mode src ↔
      Accepted sys s AsyncGen.lexAll AsyncGen.parse mode src
        AsyncGenComposition.Success := by
  rw [accepted_iff, ← AsyncGenComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
