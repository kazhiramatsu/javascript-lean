import JModelCallsAndCopies
import FlowFunctionResolutionFile
import FlowFunctionComputeFile
import FlowCallArgumentsFile
import FlowClassMatchLogFile
import FlowClassZeroFile
import FlowClassCountFile
import FlowClassSeriesFile
import FlowResizeBoundFile
import FlowResizeZeroFile
import FlowTypedCopyOffsetFile
import FlowResizeEditFile

/-!
Keep lexical resolution and argument aliasing sensitive to the invocation mode.
Match iterations and iterator edits retain every intermediate observation.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem function_resolution {m : FunctionResolution.Mode} :
    FunctionResolution.Pass m mode src ↔
      m.includes mode = true ∧
      Accepted sys s FunctionResolution.lex (FunctionResolution.read m) mode src
        (FunctionResolutionComposition.Observed mode) := by
  rw [← FunctionResolutionComposition.pass_iff,accepted_iff]
  rfl

theorem call_arguments {m : CallArguments.Mode} :
    CallArguments.Pass m mode src ↔
      m.includes mode = true ∧
      Accepted sys s CallArguments.lex (CallArguments.read m) mode src
        (CallArgumentsComposition.Observed mode) := by
  rw [← CallArgumentsComposition.pass_iff,accepted_iff]
  rfl

theorem regexp_match_order :
    RegExpMatchOrder.Pass mode src ↔ ∃ a b,
      Accepted sys s (PrefixCountScan.lexCut a b) RegExpMatchOrder.parse mode src
        RegExpMatchOrder.OrderFlow.Complete := by
  rw [← RegExpMatchOrder.OrderFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_zero :
    RegExpZero.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpZero.parse mode src
        RegExpZero.ZeroFlow.Complete := by
  rw [← RegExpZero.ZeroFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_count :
    RegExpCount.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpCount.parse mode src
        RegExpCount.CountFlow.Complete := by
  rw [← RegExpCount.CountFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_series :
    RegExpSeries.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpSeries.parse mode src
        RegExpSeries.SeriesFlow.Complete := by
  rw [← RegExpSeries.SeriesFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem resize_zero :
    TypedRABZero.Staged.Pass mode src ↔
      groupedSource sys s TypedRABZero.read TypedRABZero.grouped mode src
        ResizeZero.Passed := by
  rw [grouped_source_iff, ← ResizeZero.pass_iff]
  rfl

theorem resize_edit :
    IteratorResizeEdit.Staged.Pass mode src ↔
      groupedSource sys s IteratorResizeEdit.readPiece IteratorResizeEdit.grouped mode src
        ResizeEdit.Passed := by
  rw [grouped_source_iff, ← ResizeEdit.pass_iff]
  rfl

theorem function_compute :
    FunctionCompute.Pass mode src ↔
      Accepted sys s FunctionCompute.lex FunctionCompute.parse mode src
        (FunctionComputeComposition.Observed mode) := by
  rw [accepted_iff, ← FunctionComputeComposition.pass_iff]
  rfl

theorem resize_bound :
    TypedRABBound.Pass mode src ↔
      Accepted sys s TypedRABBound.lexAll TypedRABBound.parse mode src
        ResizeBound.Checked := by
  rw [accepted_iff, ← ResizeBound.pass_iff]
  rfl

theorem typed_copy_offset :
    TypedCopyOffset.Pass mode src ↔
      Accepted sys s TypedCopyOffset.lexAll TypedCopyOffset.parse mode src
        TypedCopyOffsetComposition.Checked := by
  rw [accepted_iff, ← TypedCopyOffsetComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
