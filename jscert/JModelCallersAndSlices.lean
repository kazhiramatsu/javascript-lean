import JModelParametersAndConversions
import FlowSineClosureFile
import FlowFunctionAccessFile
import FlowStrictCallerFile
import FlowLegacyCallerFile
import FlowClassStringOverrideExact
import FlowClassStringCustomGap
import FlowResizeSetTargetVerified
import FlowResizeBorrowedSliceFile
import FlowResizeSavedSliceFile

/-!
Account for caller mode selection, conversion through user functions and borrowed slice observations.
The strict caller parser fixes the script mode independently of the dynamic code choice.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem access_mode {m : FunctionAccess.Mode} :
    FunctionAccess.Pass m mode src ↔
      m.includes mode = true ∧
      Accepted sys s FunctionAccess.lex (FunctionAccess.read m) mode src
        (FunctionAccessComposition.Observed mode) := by
  rw [← FunctionAccessComposition.pass_iff,accepted_iff]
  rfl

theorem strict_caller {dynamic : Bool} :
    StrictCaller.Pass dynamic src ↔
      Accepted sys s StrictCaller.lexAll StrictCaller.parse true src
        (StrictCallerComposition.Verified dynamic) := by
  rw [← StrictCallerComposition.pass_iff,accepted_iff]
  rfl

theorem string_override :
    StringOverride.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringCreationScan.lexCut a b) StringOverride.parse mode src
        StringOverride.OverrideFlow.Complete := by
  rw [← StringOverride.OverrideFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_custom :
    StringCustom.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringCreationScan.lexCut a b) StringCustom.parse mode src
        StringCustom.CustomFlow.Complete := by
  rw [← StringCustom.CustomFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem borrowed_slice :
    IteratorResizeSlice.Staged.Pass mode src ↔
      ∃ header body items, src = script mode (header ++ body) ∧ headerOK header = true ∧
        (∃ tree, Flow.Runs sys (decodeChunks IteratorResizeSlice.read true tree) s (items,body) s) ∧
        BorrowedSlice.Passed items := by
  rw [← BorrowedSlice.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr fragments_iff.symm Iff.rfl))

theorem resize_set_target :
    TypedRABSetTarget.Staged.Pass mode src ↔
      groupedSource sys s TypedRABSetTarget.readPiece TypedRABSetTarget.grouped mode src
        ResizeSetTarget.Passed := by
  rw [grouped_source_iff, ← ResizeSetTarget.pass_iff]
  rfl

theorem retained_slice :
    IteratorSavedSlice.Staged.Pass mode src ↔
      groupedSource sys s IteratorSavedSlice.read IteratorSavedSlice.Staged.grouped mode src
        RetainedSlice.Passed := by
  rw [grouped_source_iff, ← RetainedSlice.pass_iff]
  rfl

theorem sine_closure :
    SineClosure.Pass mode src ↔
      Accepted sys s SineClosure.lex SineClosure.parse mode src
        (SineClosureComposition.Observed mode) := by
  rw [accepted_iff, ← SineClosureComposition.pass_iff]
  rfl

theorem legacy_caller {helper : Bool} :
    LegacyCaller.Pass helper mode src ↔
      Accepted sys s SearchScripts.lexAll LegacyCaller.parseProgram mode src
        (LegacyCallerComposition.Completes mode helper) := by
  rw [accepted_iff, ← LegacyCallerComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
