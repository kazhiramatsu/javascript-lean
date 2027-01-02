import JModelEvalAndTrace
import FlowFunctionNewFile
import FlowFunctionReturnFile
import FlowFunctionAliasFile
import FlowClassRegExpWordIteratorFile
import FlowClassRegExpWordFallbackFile
import FlowClassMatchPoisonFile
import FlowClassMatchSnapshotFile
import FlowResizeSliceFile
import FlowResizeSpeciesFile
import FlowResizeMapSpeciesFile
import FlowResizeCopyFile
import FlowResizeFillFile
import FlowResizeFillOneFile

/-!
Function creation and invocation, match result identities and
copy boundaries. Preserve the explicit mode gates and command
grouping from each of the registered file judgments.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem function_return {m : FunctionReturn.Mode} :
    FunctionReturn.Pass m mode src ↔
      m.includes mode = true ∧
      Accepted sys s FunctionReturn.lex (FunctionReturn.read m) mode src
        (FunctionReturnComposition.Observed mode) := by
  rw [← FunctionReturnComposition.pass_iff,accepted_iff]
  rfl

theorem function_alias {m : FunctionAlias.Mode} :
    FunctionAlias.Pass m mode src ↔
      m.includes mode = true ∧
      Accepted sys s FunctionAlias.lex (FunctionAlias.read m) mode src
        (FunctionAliasComposition.Observed mode) := by
  rw [← FunctionAliasComposition.pass_iff,accepted_iff]
  rfl

theorem regexp_word_iterator :
    RegExpWordIterator.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpWordScan.lexCut a b) RegExpWordIterator.parse mode src
        RegExpWordIterator.WordFlow.Complete := by
  rw [← RegExpWordIterator.WordFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_word_fallback :
    RegExpWordFallback.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpWordScan.lexCut a b) RegExpWordFallback.parse mode src
        RegExpWordFallback.BindingFlow.Complete := by
  rw [← RegExpWordFallback.BindingFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_match_poison :
    RegExpMatchPoison.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpMatchScan.lexCut a b) RegExpMatchPoison.parse mode src
        RegExpMatchPoison.PoisonFlow.Complete := by
  rw [← RegExpMatchPoison.PoisonFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_match_snapshot :
    RegExpMatchSnapshot.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpMatchScan.lexCut a b) RegExpMatchSnapshot.parse mode src
        RegExpMatchSnapshot.SnapshotFlow.Complete := by
  rw [← RegExpMatchSnapshot.SnapshotFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem regexp_match_snapshot_checked :
    RegExpMatchSnapshot.SnapshotFlow.CheckedPass mode src ↔ ∃ a b,
      Accepted sys s (RegExpMatchScan.lexCut a b) RegExpMatchSnapshot.parse mode src
        RegExpMatchSnapshot.SnapshotFlow.Checked := by
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem typed_rab_slice :
    TypedRABSlice.Staged.Pass mode src ↔
      groupedSource sys s TypedRABSlice.read TypedRABSlice.grouped mode src
        ResizeSlice.Passed := by
  rw [grouped_source_iff, ← ResizeSlice.pass_iff]
  rfl


theorem typed_rab_species :
    TypedRABSpecies.Staged.Pass mode src ↔
      groupedSource sys s TypedRABSpecies.read TypedRABSpecies.grouped mode src
        ResizeSpecies.Passed := by
  rw [grouped_source_iff, ← ResizeSpecies.pass_iff]
  rfl


theorem typed_rab_map_species :
    TypedRABMapSpecies.Staged.Pass mode src ↔
      groupedSource sys s TypedRABMapSpecies.read TypedRABMapSpecies.grouped mode src
        ResizeMapSpecies.Passed := by
  rw [grouped_source_iff, ← ResizeMapSpecies.pass_iff]
  rfl


theorem typed_rab_copy :
    TypedRABCopy.Staged.Pass mode src ↔
      groupedSource sys s TypedRABCopy.read TypedRABCopy.grouped mode src
        ResizeCopy.Passed := by
  rw [grouped_source_iff, ← ResizeCopy.pass_iff]
  rfl


theorem typed_rab_fill :
    TypedRABFill.Staged.Pass mode src ↔
      groupedSource sys s TypedRABFill.read TypedRABFill.grouped mode src
        ResizeFill.Passed := by
  rw [grouped_source_iff, ← ResizeFill.pass_iff]
  rfl

theorem function_new {m : FunctionNew.Mode} :
    FunctionNew.Pass m mode src ↔
      Accepted sys s FunctionNew.lex (FunctionNew.read m) mode src
        FunctionNewComposition.Observed := by
  rw [accepted_iff, ← FunctionNewComposition.pass_iff]
  rfl

theorem typed_rab_fill_one :
    TypedRABFillOne.Pass mode src ↔
      Accepted sys s TypedRABFillOne.lexAll TypedRABFillOne.parse mode src
        ResizeFillOne.Checked := by
  rw [accepted_iff, ← ResizeFillOne.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
