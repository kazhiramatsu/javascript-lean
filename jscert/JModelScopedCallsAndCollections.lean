import JModelResolutionAndIterations
import FlowWithEvalFile
import FlowWithCaptureFile
import FlowCallWithFile
import FlowClassCollectorEquiv
import FlowClassHomeScript
import FlowClassHomeRealm
import FlowResizeBatchFile
import FlowResizeOriginFile

/-!
Retain sloppy scope witnesses and the parsed execution bound for collected matches.
Use each ordered view edit to expose the complete grouped result.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem with_eval :
    WithEval.Pass mode src ↔
      mode = false ∧
      Accepted sys s WithEval.lex WithEval.parse mode src
        WithEvalComposition.Observed := by
  rw [← WithEvalComposition.pass_iff,accepted_iff]
  rfl

theorem with_capture {m : WithCapture.Mode} :
    WithCapture.Pass m mode src ↔
      mode = false ∧
      Accepted sys s WithCapture.lex (WithCapture.read m) mode src
        WithCaptureComposition.Observed := by
  rw [← WithCaptureComposition.pass_iff,accepted_iff]
  rfl

theorem call_with :
    CallWith.Pass mode src ↔
      mode = false ∧
      Accepted sys s CallWith.lex CallWith.parse mode src
        CallWithComposition.Observed := by
  rw [← CallWithComposition.pass_iff,accepted_iff]
  rfl

theorem regexp_collect :
    RegExpCollect.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpCollect.parse mode src
        RegExpCollect.CollectionFlow.Accepted := by
  rw [← RegExpCollect.CollectionFlow.checked_pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_method :
    StringMethod.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) StringMethod.parse mode src
        StringMethod.HomeFlow.Complete := by
  rw [← StringMethod.HomeFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_method_realm :
    StringMethodRealm.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) StringMethodRealm.parse mode src
        StringMethod.HomeFlow.Complete := by
  rw [← StringMethodRealm.HomeFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem resize_batch :
    TypedRABBatch.Staged.Pass mode src ↔
      groupedSource sys s TypedRABBatch.readPiece TypedRABBatch.grouped mode src
        ResizeBatch.Passed := by
  rw [grouped_source_iff, ← ResizeBatch.pass_iff]
  rfl

theorem resize_origin :
    TypedRABOrigin.Staged.Pass mode src ↔
      groupedSource sys s TypedRABOrigin.readPiece TypedRABOrigin.grouped mode src
        ResizeOrigin.Passed := by
  rw [grouped_source_iff, ← ResizeOrigin.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
