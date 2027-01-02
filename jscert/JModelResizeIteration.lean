import JModelFiles
import JModelAnnexAndTransfers
import FlowClassicForEmptyFile
import FlowClassicForCellsFile
import FlowClassicForCellsEvalFile
import FlowClassicForInEvalFile
import FlowClassRegExpCallbackFile
import FlowClassRegExpAttributesFile
import FlowClassRegExpReplaceStateFile
import FlowClassRegExpMatchErrorFile
import FlowTypedFreezeFile
import FlowTypedDefineSeriesFile
import FlowTypedViewLengthFile
import FlowIteratorResizeFile
import FlowTypedRABIteratorFile

/-!
Preserve the tokens inspected by the nested eval proof, including
the exact spelling of each eval body. Typed property commands share
the fragment decoder with the other resizable buffer operations.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem retained_iff {T P : Type} {lexer : String → JsProof.Result T}
    {parser : T → Option P} {seen : T → P → Prop} :
    Accepted sys s lexer some mode src (fun ts => ∃ p, parser ts = some p ∧ seen ts p) ↔
      ∃ ts p, LexedWith lexer mode src ts ∧ parser ts = some p ∧ seen ts p := by
  rw [accepted_iff]
  constructor
  · rintro ⟨ts,_,lex,eq,p,parsed,checked⟩
    cases eq
    exact ⟨ts,p,lex,parsed,checked⟩
  · rintro ⟨ts,p,lex,parsed,checked⟩
    exact ⟨ts,ts,lex,rfl,p,parsed,checked⟩

theorem classic_for_empty {kind : ClassicForEmpty.Context} :
    ClassicForEmpty.Pass kind mode src ↔
      Accepted sys s ClassicForEmpty.lex some mode src
        (fun ts => ∃ p, ClassicForEmpty.read kind ts = some p ∧
          (kind = .nested → ClassicForEmpty.Decoded ts p) ∧
          ClassicForEmptyComposition.Observed kind mode p) := by
  rw [retained_iff, ← ClassicForEmptyComposition.pass_iff]
  rfl

theorem classic_for_in_eval :
    ClassicForInEval.Pass mode src ↔
      Accepted sys s ClassicForInEval.lex some mode src
        (fun ts => ∃ p, ClassicForInEval.parse ts = some p ∧
          ClassicForInEval.Source ts p ∧ ClassicForInEvalComposition.Observed mode p ∧
          ∀ strict, ClassicForInEvalComposition.Observed strict p) := by
  rw [retained_iff, ← ClassicForInEvalComposition.pass_iff]
  rfl

theorem classic_for_cells_eval :
    ClassicForCellsEval.Pass mode src ↔ mode = false ∧
      Accepted sys s ClassicForCellsEval.lex ClassicForCellsEval.parse mode src
        ClassicForCellsEvalComposition.Observed := by
  rw [accepted_iff, ← ClassicForCellsEvalComposition.pass_iff]
  rfl

theorem typed_define_series :
    TypedDefineSeries.Pass mode src ↔
      groupedSource sys s TypedDefineSeries.readPiece TypedDefineSeries.grouped mode src
        TypedDefineSeriesComposition.Checked := by
  rw [grouped_source_iff, ← TypedDefineSeriesComposition.pass_iff]
  rfl

theorem reg_exp_callback :
    RegExpCallback.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpCallback.parse mode src
        RegExpCallback.CallbackFlow.Complete := by
  rw [← RegExpCallback.CallbackFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_attributes :
    RegExpAttributes.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpAttributes.parse mode src
        RegExpAttributes.AttributeFlow.Complete := by
  rw [← RegExpAttributes.AttributeFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_replace_state :
    RegExpReplaceState.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpScan.lexCut a b) RegExpReplaceState.parse mode src
        RegExpReplaceState.ReplaceFlow.Complete := by
  rw [← RegExpReplaceState.ReplaceFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_match_error :
    RegExpMatchError.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpMatchScan.lexCut a b) RegExpMatchError.parse mode src
        RegExpMatchError.ErrorFlow.Complete := by
  rw [← RegExpMatchError.ErrorFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem classic_for_cells :
    ClassicForCells.Pass mode src ↔
      Accepted sys s ClassicForCells.lex ClassicForCells.parse mode src
        ClassicForCellsComposition.Observed := by
  rw [accepted_iff, ← ClassicForCellsComposition.pass_iff]
  rfl

theorem typed_freeze :
    TypedFreeze.Pass mode src ↔
      Accepted sys s TypedFreeze.lexAll TypedFreeze.parse mode src
        TypedFreezeComposition.Checked := by
  rw [accepted_iff, ← TypedFreezeComposition.pass_iff]
  rfl

theorem typed_view_length :
    TypedViewLength.Pass mode src ↔
      Accepted sys s TypedViewLength.lexAll TypedViewLength.parse mode src
        TypedViewLengthComposition.Checked := by
  rw [accepted_iff, ← TypedViewLengthComposition.pass_iff]
  rfl

theorem iterator_resize :
    IteratorResize.Pass mode src ↔
      Accepted sys s IteratorResize.lexAll IteratorResize.parse mode src
        IteratorResizeComposition.Checked := by
  rw [accepted_iff, ← IteratorResizeComposition.pass_iff]
  rfl

theorem typed_rab_iterator :
    TypedRABIterator.Pass mode src ↔
      Accepted sys s TypedRABIterator.lexAll TypedRABIterator.parse mode src
        TypedRABIteratorComposition.Checked := by
  rw [accepted_iff, ← TypedRABIteratorComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
