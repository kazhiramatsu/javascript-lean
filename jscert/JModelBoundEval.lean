import JModelFiles
import FlowEvalGlobalFile
import FlowEvalCellsFile
import FlowEvalVisibilityFile
import FlowEvalMetaFile
import FlowClassStringPatternObjectFile
import FlowClassStringReplaceBudget
import FlowClassStringPatternBorrowFile
import FlowClassStringPatternPairFile
import FlowClassStringPatternDirectFile
import FlowClassStringPatternOrderFile
import FlowTypedInternalFile
import FlowTypedLocaleFile
import FlowTypedLocaleFormatFile
import FlowTypedLocaleTagFile
import FlowTypedLocaleCaptureFile
import FlowArrayLocaleArgsFile
import FlowObjectLocaleControls

/-!
Preserve eval's mode restriction, string token boundaries, and locale
method selection. Checked replays in the live suite can strengthen the
preflight witness. Only the pinned witnesses are counted here.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem eval_global {helper : Bool} {m : FunctionAccess.Mode} :
    EvalGlobal.Pass helper m mode src ↔
      m.includes mode = true ∧
      Accepted sys s EvalGlobal.lex (EvalGlobal.read helper m) mode src
        (fun p => ∀ caller, m.includes caller = true → EvalGlobalComposition.Observed caller p.test) := by
  rw [accepted_iff, ← EvalGlobalComposition.pass_iff]
  rfl

theorem eval_visibility {m : FunctionAccess.Mode} :
    EvalVisibility.Pass m mode src ↔
      m.includes mode = true ∧
      Accepted sys s EvalVisibility.lex (EvalVisibility.read m) mode src
        (fun p => ∀ caller, m.includes caller = true → EvalVisibilityComposition.Observed caller p.test) := by
  rw [accepted_iff, ← EvalVisibilityComposition.pass_iff]
  rfl

theorem eval_cells :
    EvalCells.Pass mode src ↔
      mode = false ∧
      Accepted sys s EvalCells.lex EvalCells.parse mode src
        (fun p => ∃ h z, AnnexEvalComposition.Trace (EvalCellsComposition.run p) {} h z) := by
  rw [accepted_iff, ← EvalCellsComposition.pass_iff]
  rfl

theorem string_pattern_object :
    StringPatternObject.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) StringPatternObject.parse mode src
        StringPatternObject.ObjectFlow.Complete := by
  rw [← StringPatternObject.ObjectFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_replace :
    StringReplace.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringLiteralScan.lexCut a b) StringReplace.parse mode src
        StringReplace.ReplaceFlow.Complete := by
  rw [← StringReplace.ReplaceFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_pattern_borrow :
    StringPatternBorrow.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) StringPatternBorrow.parse mode src
        StringPatternBorrow.BorrowFlow.Complete := by
  rw [← StringPatternBorrow.BorrowFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_pattern_order :
    StringPatternOrder.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) StringPatternOrder.parse mode src
        StringPatternOrder.OrderFlow.Complete := by
  rw [← StringPatternOrder.OrderFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem eval_meta :
    EvalMeta.Pass mode src ↔
      Accepted sys s EvalMeta.lex EvalMeta.parse mode src
        (EvalMetaComposition.Effects mode) := by
  rw [accepted_iff, ← EvalMetaComposition.pass_iff]
  rfl

theorem typed_internal :
    TypedInternal.Pass mode src ↔
      Accepted sys s TypedInternal.lexAll TypedInternal.parse mode src
        TypedInternalComposition.Checked := by
  rw [accepted_iff, ← TypedInternalComposition.pass_iff]
  rfl

theorem typed_locale :
    TypedLocale.Pass mode src ↔
      Accepted sys s TypedLocale.lexAll TypedLocale.parse mode src
        TypedLocaleComposition.Checked := by
  rw [accepted_iff, ← TypedLocaleComposition.pass_iff]
  rfl

theorem typed_locale_format :
    TypedLocaleFormat.Pass mode src ↔
      Accepted sys s TypedLocaleFormat.lexAll TypedLocaleFormat.parse mode src
        TypedLocaleFormatComposition.Checked := by
  rw [accepted_iff, ← TypedLocaleFormatComposition.pass_iff]
  rfl

theorem typed_locale_tag :
    TypedLocaleTag.Pass mode src ↔
      Accepted sys s TypedLocaleTag.lexAll TypedLocaleTag.parse mode src
        TypedLocaleTagComposition.Checked := by
  rw [accepted_iff, ← TypedLocaleTagComposition.pass_iff]
  rfl

theorem typed_locale_capture :
    TypedLocaleCapture.Pass mode src ↔
      Accepted sys s TypedLocaleCapture.lexAll TypedLocaleCapture.parse mode src
        TypedLocaleCaptureComposition.Checked := by
  rw [accepted_iff, ← TypedLocaleCaptureComposition.pass_iff]
  rfl

theorem array_locale_args :
    ArrayLocaleElements.Args.Pass mode src ↔
      Accepted sys s ArrayLocaleElements.Args.lexAll ArrayLocaleElements.Args.parse mode src
        ArrayLocaleArgsComposition.Checked := by
  rw [accepted_iff, ← ArrayLocaleArgsComposition.pass_iff]
  rfl

theorem object_locale {helper} :
    ObjectLocale.Pass helper mode src ↔
      Accepted sys s ObjectLocale.lexAll ObjectLocale.parse mode src
        (ObjectLocaleComposition.Checked helper mode) := by
  rw [accepted_iff, ← ObjectLocaleComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
