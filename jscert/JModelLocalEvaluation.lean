import JModelFiles
import FlowAnnexLocalFile
import FlowAnnexRealmFile
import FlowEvalErrorsFile
import FlowEvalResultFile
import FlowClassRegExpCustomFile
import FlowClassRegExpNamedFile
import FlowClassStringExpressionFile
import FlowClassStringAbruptFile
import FlowClassStringConcatFile
import FlowClassStringBorrowedFile
import FlowClassStringConcatEffectFile
import FlowClassStringGetterFile
import FlowTypedRangeFile
import FlowTypedRangeGateFile
import FlowTypedRangeFillFile
import FlowTypedRangeDetachFile
import FlowTypedRangeReturnFile
import FlowTypedWindowFile
import FlowTypedWindowGateFile
import FlowTypedWindowSizesFile
import FlowTypedWindowAliasFile

/-!
Local declarations and nested eval retain their mode and helper flags.
Cuts select the same literal and regular expression readers as the
original proofs. A window observation retains the selected area.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem annex_local {flag} :
    AnnexLocal.Pass flag mode src ↔ mode = false ∧
      Accepted sys s AnnexLocal.lex AnnexLocal.parse mode src
        (AnnexLocalComposition.Verified flag) := by
  rw [accepted_iff, ← AnnexLocalComposition.pass_iff]
  rfl

theorem eval_result :
    EvalResult.Pass mode src ↔
      Accepted sys s EvalResult.lex EvalResult.parse mode src
        (fun p => ∃ os t, EvalResultComposition.Observed mode p os t) := by
  rw [accepted_iff, ← EvalResultComposition.pass_iff]
  exact exists_congr fun _ => exists_congr fun _ => by simp only [exists_and_left]

theorem reg_exp_custom :
    RegExpCustom.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpCustom.parse mode src
        RegExpCustom.CustomFlow.Complete := by
  rw [← RegExpCustom.CustomFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_named :
    RegExpNamed.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpNamed.parse mode src
        RegExpNamed.NamedFlow.Complete := by
  rw [← RegExpNamed.NamedFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_expression :
    StringExpression.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringLiteralScan.lexCut a b) StringExpression.parse mode src
        StringExpression.ExpressionFlow.Complete := by
  rw [← StringExpression.ExpressionFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_abrupt :
    StringAbrupt.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringLiteralScan.lexCut a b) StringAbrupt.parse mode src
        StringAbrupt.AbruptFlow.Complete := by
  rw [← StringAbrupt.AbruptFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_concat :
    StringConcat.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringLiteralScan.lexCut a b) StringConcat.parse mode src
        StringConcat.ConcatFlow.Complete := by
  rw [← StringConcat.ConcatFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_borrowed :
    StringBorrowed.Pass mode src ↔ ∃ a b,
      Accepted sys s (TypedArrayConversionScan.lexCut a b) StringBorrowed.parse mode src
        StringBorrowed.BorrowFlow.Complete := by
  rw [← StringBorrowed.BorrowFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_concat_effect :
    StringConcatEffect.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringLiteralScan.lexCut a b) StringConcatEffect.parse mode src
        StringConcatEffect.EffectFlow.Complete := by
  rw [← StringConcatEffect.EffectFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_getter :
    StringGetter.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) StringGetter.parse mode src
        StringGetter.GetterFlow.Complete := by
  rw [← StringGetter.GetterFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem annex_realm :
    AnnexRealm.Pass mode src ↔
      Accepted sys s AnnexRealm.lex AnnexRealm.parse mode src
        (AnnexRealmComposition.Observed mode) := by
  rw [accepted_iff, ← AnnexRealmComposition.pass_iff]
  rfl

theorem eval_errors {helper} :
    EvalErrors.Pass helper mode src ↔
      Accepted sys s SearchScripts.lexAll EvalErrors.parseProgram mode src
        (EvalErrorsComposition.Observed mode helper) := by
  rw [accepted_iff, ← EvalErrorsComposition.pass_iff]
  rfl

theorem typed_range :
    TypedRange.Pass mode src ↔
      Accepted sys s TypedRange.lexAll TypedRange.parse mode src
        TypedRangeComposition.Checked := by
  rw [accepted_iff, ← TypedRangeComposition.pass_iff]
  rfl

theorem typed_range_gate :
    TypedRangeGate.Pass mode src ↔
      Accepted sys s TypedRangeGate.lexAll TypedRangeGate.parse mode src
        TypedRangeGateComposition.Checked := by
  rw [accepted_iff, ← TypedRangeGateComposition.pass_iff]
  rfl

theorem typed_range_fill :
    TypedRangeFill.Pass mode src ↔
      Accepted sys s TypedRangeFill.lexAll TypedRangeFill.parse mode src
        TypedRangeFillComposition.Checked := by
  rw [accepted_iff, ← TypedRangeFillComposition.pass_iff]
  rfl

theorem typed_range_detach :
    TypedRangeDetach.Pass mode src ↔
      Accepted sys s TypedRangeDetach.lexAll TypedRangeDetach.parse mode src
        TypedRangeDetachComposition.Checked := by
  rw [accepted_iff, ← TypedRangeDetachComposition.pass_iff]
  rfl

theorem typed_range_return :
    TypedRangeReturn.Pass mode src ↔
      Accepted sys s TypedRangeReturn.lexAll TypedRangeReturn.parse mode src
        TypedRangeReturnComposition.Checked := by
  rw [accepted_iff, ← TypedRangeReturnComposition.pass_iff]
  rfl

theorem typed_window :
    TypedWindow.Pass mode src ↔
      Accepted sys s TypedWindow.lexAll TypedWindow.parse mode src
        TypedWindowComposition.Checked := by
  rw [accepted_iff, ← TypedWindowComposition.pass_iff]
  rfl

theorem typed_window_gate :
    TypedWindowGate.Pass mode src ↔
      Accepted sys s TypedWindowGate.lexAll TypedWindowGate.parse mode src
        TypedWindowGateComposition.Checked := by
  rw [accepted_iff, ← TypedWindowGateComposition.pass_iff]
  rfl

theorem typed_window_sizes :
    TypedWindowSizes.Pass mode src ↔
      Accepted sys s TypedWindowSizes.lexAll TypedWindowSizes.parse mode src
        TypedWindowSizesComposition.Checked := by
  rw [accepted_iff, ← TypedWindowSizesComposition.pass_iff]
  rfl

theorem typed_window_alias {area} :
    TypedWindowAlias.Pass area mode src ↔
      Accepted sys s TypedWindowAlias.lexAll (TypedWindowAlias.parse area) mode src
        (TypedWindowAliasComposition.Checked area) := by
  rw [accepted_iff, ← TypedWindowAliasComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
