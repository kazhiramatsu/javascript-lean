import JModelFiles
import JModelNumbers
import FlowErrorOptionFile
import FlowErrorSequenceFile
import FlowErrorBagFile
import FlowErrorCreateFile
import FlowAggregateFieldsFile
import FlowAggregateTargetFile
import FlowAggregateIterFailureFile
import FlowAggregateIterFile
import FlowClassStringTagFile
import FlowClassStringCastFile
import FlowClassStringCallbackFile
import FlowClassStringLocaleUnicodeFile
import FlowClassStringComparePlainFile
import FlowClassStringCompareLocaleFile
import FlowClassStringComparePairFile
import FlowClassStringFallbackPlainFile
import FlowClassStringFallbackLocaleFile
import FlowTryCompletionFile
import FlowTryIntegerFile
import FlowJumpCatchFile
import FlowJumpLineFile

/-!
Preserve error construction, aggregate iteration, string conversion
and jump observations in the source projections. Sections retain their
actual text and the first assertion number.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem throw_operand (x y : Values.Number) (op : Objects.Compound.Binary) :
    (Compound.BinaryArithmetic.run x y op).map Values.Datum.number =
      ThrowValue.compute op (.number x) (.number y) := by
  rw [Numbers.binary]
  rfl

theorem aggregate_iter_failure :
    AggregateIter.FailurePass mode src ↔
      ∃ header body cases, src = script mode (header ++ body) ∧ headerGrammar header = true ∧
        AggregateIter.Sections body cases ∧ AggregateIterComposition.Series cases 1 := by
  rw [← AggregateIterComposition.failure_pass_iff]
  exact exists_congr fun h => exists_congr fun _ => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr (iff_of_eq (congrArg (· = true) (headerOK_eq h))) Iff.rfl)

theorem string_locale_unicode :
    StringLocaleUnicode.Pass mode src ↔
      ∃ header body, src = script mode (header ++ body) ∧ headerGrammar header = true ∧
        StringLocaleUnicode.LocaleFlow.Complete body := by
  rw [← StringLocaleUnicode.LocaleFlow.pass_iff]
  exact exists_congr fun h => exists_congr fun _ =>
    and_congr Iff.rfl (and_congr (iff_of_eq (congrArg (· = true) (headerOK_eq h))) Iff.rfl)

theorem string_cast :
    StringCast.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) StringCast.parse mode src
        StringCast.CastFlow.Complete := by
  rw [← StringCast.CastFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_callback :
    StringCallback.Pass mode src ↔ ∃ a b,
      Accepted sys s (DataViewNumericScan.lexCut a b) StringCallback.parse mode src
        StringCallback.CallFlow.Complete := by
  rw [← StringCallback.CallFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_case_checks :
    StringCaseChecks.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringLiteralScan.lexCut a b) StringCaseChecks.parse mode src
        StringCaseChecks.CasesFlow.Complete := by
  rw [← StringCaseChecks.CasesFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_locale_fields :
    StringLocaleFields.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringLiteralScan.lexCut a b) StringLocaleFields.parse mode src
        StringLocaleFields.CasesFlow.Complete := by
  rw [← StringLocaleFields.CasesFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_case_projection :
    StringCaseProjection.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringLiteralScan.lexCut a b) StringCaseProjection.parse mode src
        StringCaseProjection.PairFlow.Complete := by
  rw [← StringCaseProjection.PairFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_case_fallback :
    StringCaseFallback.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringLiteralScan.lexCut a b) StringCaseFallback.parse mode src
        StringCaseFallback.FallbackFlow.Complete := by
  rw [← StringCaseFallback.FallbackFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem string_locale_fallback :
    StringLocaleFallback.Pass mode src ↔ ∃ a b,
      Accepted sys s (StringLiteralScan.lexCut a b) StringLocaleFallback.parse mode src
        StringLocaleFallback.FallbackFlow.Complete := by
  rw [← StringLocaleFallback.FallbackFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem error_cause {helper : Bool} :
    ErrorCause.Pass helper mode src ↔
      Accepted sys s ErrorCause.lex ErrorCause.parse mode src
        (ErrorCauseComposition.Observed helper) := by
  rw [accepted_iff, ← ErrorCauseComposition.pass_iff]
  rfl

theorem error_sequence {helper : Bool} :
    ErrorSequence.Pass helper mode src ↔
      Accepted sys s ErrorSequence.lex ErrorSequence.parse mode src
        (ErrorSequenceComposition.Observed helper) := by
  rw [accepted_iff, ← ErrorSequenceComposition.pass_iff]
  rfl

theorem error_receiver_bag :
    ErrorReceiverBag.Pass mode src ↔
      Accepted sys s ErrorReceiverBag.lexAll ErrorReceiverBag.parse mode src
        ErrorReceiverBagComposition.Verified := by
  rw [accepted_iff, ← ErrorReceiverBagComposition.pass_iff]
  rfl

theorem error_create_copy :
    ErrorCreateCopy.Pass mode src ↔
      Accepted sys s ErrorCreateCopy.lexAll ErrorCreateCopy.parse mode src
        ErrorCreateCopyComposition.Verified := by
  rw [accepted_iff, ← ErrorCreateCopyComposition.pass_iff]
  rfl

theorem aggregate_fields {helper : Bool} :
    AggregateFields.Pass helper mode src ↔
      Accepted sys s AggregateFields.lex AggregateFields.parse mode src
        (AggregateFieldsComposition.Observed helper) := by
  rw [accepted_iff, ← AggregateFieldsComposition.pass_iff]
  rfl

theorem aggregate_target {dynamic : Bool} :
    AggregateTarget.Pass dynamic mode src ↔
      Accepted sys s AggregateTarget.lex AggregateTarget.parse mode src
        (AggregateTargetComposition.Observed dynamic) := by
  rw [accepted_iff, ← AggregateTargetComposition.pass_iff]
  rfl

theorem aggregate_iter {kind : AggregateIter.Mode} :
    AggregateIter.Pass kind mode src ↔
      Accepted sys s AggregateIter.lex AggregateIter.parse mode src
        (AggregateIterComposition.Observed kind) := by
  rw [accepted_iff, ← AggregateIterComposition.pass_iff]
  rfl

theorem string_raw_tag :
    StringRawTag.Pass mode src ↔
      Accepted sys s StringRawTag.lexAll StringRawTag.parse mode src
        StringRawTag.TagFlow.Complete := by
  rw [accepted_iff, ← StringRawTag.TagFlow.pass_iff]
  rfl

theorem try_completion :
    TryCompletion.Pass mode src ↔
      Accepted sys s TryCompletion.lex TryCompletion.parse mode src
        TryCompletionComposition.Observed := by
  rw [accepted_iff, ← TryCompletionComposition.pass_iff]
  rfl

theorem try_integer :
    TryInteger.Pass mode src ↔
      Accepted sys s TryInteger.lex TryInteger.parse mode src
        TryIntegerComposition.Observed := by
  rw [accepted_iff, ← TryIntegerComposition.pass_iff]
  rfl

theorem jump_catch :
    JumpCatch.Pass mode src ↔
      Accepted sys s JumpCatch.lex JumpCatch.parse mode src
        JumpCatchComposition.Observed := by
  rw [accepted_iff, ← JumpCatchComposition.pass_iff]
  rfl

theorem jump_line :
    JumpLine.Pass mode src ↔
      Accepted sys s JumpLine.lex JumpLine.parse mode src
        JumpLineComposition.Observed := by
  rw [accepted_iff, ← JumpLineComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
