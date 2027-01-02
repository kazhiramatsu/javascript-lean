import JModelFiles
import FlowForOfUsingFile
import FlowIfChoiceFile
import FlowIfChoiceEvalFile
import FlowTryLoopFile
import FlowTryFinallyFile
import FlowTryFunctionFile
import FlowTryForInFile
import FlowTryCatchFile
import FlowTryReceiverFile
import FlowClassRegExpEscapeFile
import FlowClassRegExpEscapeParts
import FlowClassRegExpEscapeTypeFile
import FlowClassRegExpEscapeLoopFile
import FlowClassRegExpUnicodeErrorFile
import FlowClassStringPairFile
import FlowTypedRelativeFile
import FlowTypedChangeFile
import FlowTypedChangePreservesFile
import FlowTypedChangeKindFile
import FlowTypedChangeLengthFile
import FlowTypedChangeInvalidFile

/-!
Retain resource cleanup, exception handlers and mode-specific observations
when projecting the interpreter onto the registered source grammar.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem for_of_using {g : ForOf.Using.Goal} :
    ForOf.Using.Pass g mode src ↔
      (g = .asyncModule → mode = false) ∧
      Accepted sys s AsyncFromSync.lexAll (ForOf.Using.parse g) mode src
        (ForOfUsingComposition.Verified g) := by
  rw [accepted_iff, ← ForOfUsingComposition.pass_iff]
  constructor
  · rintro ⟨goal,h,b,ts,p,eq,header,read,_,parsed,fact⟩
    exact ⟨goal,ts,p,⟨h,b,eq,header,read⟩,parsed,fact⟩
  · rintro ⟨goal,ts,p,⟨h,b,eq,header,read⟩,parsed,fact⟩
    exact ⟨goal,h,b,ts,p,eq,header,read,AsyncFromSync.scanned read,parsed,fact⟩

theorem for_of_using_module :
    ForOf.Using.ModulePass src ↔
      Accepted sys s AsyncFromSync.lexAll (ForOf.Using.parse .asyncModule) false src
        (ForOfUsingComposition.Verified .asyncModule) := by
  change ForOf.Using.Pass .asyncModule false src ↔ _
  rw [for_of_using (sys:=sys) (s:=s)]
  exact ⟨And.right,fun h => ⟨fun _ => rfl,h⟩⟩

theorem try_receiver :
    TryReceiver.Pass mode src ↔
      mode = false ∧ Accepted sys s TryReceiver.lex TryReceiver.parse mode src
        TryReceiverComposition.Observed := by
  rw [accepted_iff, ← TryReceiverComposition.pass_iff]
  rfl

theorem reg_exp_escape_parts :
    RegExpEscapeParts.Pass mode src ↔ ∃ ss,
      Accepted sys s (RegExpModifierParts.lex ss) RegExpEscape.parse mode src
        RegExpEscape.EscapeFlow.Complete := by
  rw [← RegExpEscape.EscapeFlow.parts_iff]
  exact exists_congr (fun _ => accepted_iff.symm)

theorem typed_change_invalid {detach : Bool} :
    TypedChangeInvalid.Pass detach mode src ↔
      Accepted sys s TypedChangeInvalid.lexAll TypedChangeInvalid.parse mode src
        (TypedChangeInvalidComposition.Verified detach) := by
  rw [accepted_iff, ← TypedChangeInvalidComposition.pass_iff]
  rfl

theorem reg_exp_escape :
    RegExpEscape.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpEscape.parse mode src
        RegExpEscape.EscapeFlow.Complete := by
  rw [← RegExpEscape.EscapeFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_escape_type :
    RegExpEscapeType.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpEscapeType.parse mode src
        RegExpEscapeType.TypeFlow.Complete := by
  rw [← RegExpEscapeType.TypeFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_escape_loop :
    RegExpEscapeLoop.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpEscapeLoopScan.lexCut a b) RegExpEscapeLoop.parse mode src
        RegExpEscapeLoop.LoopFlow.Complete := by
  rw [← RegExpEscapeLoop.LoopFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_unicode_error :
    RegExpUnicodeError.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpUnicodeError.parse mode src
        RegExpUnicodeError.ErrorFlow.Complete := by
  rw [← RegExpUnicodeError.ErrorFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem if_choice :
    IfChoice.Pass mode src ↔
      Accepted sys s IfChoice.lex IfChoice.parse mode src
        IfChoiceComposition.Observed := by
  rw [accepted_iff, ← IfChoiceComposition.pass_iff]
  rfl

theorem if_choice_eval :
    IfChoiceEval.Pass mode src ↔
      Accepted sys s IfChoiceEval.lex IfChoiceEval.parse mode src
        IfChoiceEvalComposition.Observed := by
  rw [accepted_iff, ← IfChoiceEvalComposition.pass_iff]
  rfl

theorem try_loop :
    TryLoop.Pass mode src ↔
      Accepted sys s TryLoop.lex TryLoop.parse mode src
        TryLoopComposition.Observed := by
  rw [accepted_iff, ← TryLoopComposition.pass_iff]
  rfl

theorem try_finally :
    TryFinally.Pass mode src ↔
      Accepted sys s TryFinally.lex TryFinally.parse mode src
        TryFinallyComposition.Observed := by
  rw [accepted_iff, ← TryFinallyComposition.pass_iff]
  rfl

theorem try_function :
    TryFunction.Pass mode src ↔
      Accepted sys s TryFunction.lex TryFunction.parse mode src
        TryFunctionComposition.Observed := by
  rw [accepted_iff, ← TryFunctionComposition.pass_iff]
  rfl

theorem try_for_in :
    TryForIn.Pass mode src ↔
      Accepted sys s TryForIn.lex TryForIn.parse mode src
        TryForInComposition.Observed := by
  rw [accepted_iff, ← TryForInComposition.pass_iff]
  rfl

theorem try_catch :
    TryCatch.Pass mode src ↔
      Accepted sys s TryCatch.lex TryCatch.parse mode src
        TryCatchComposition.Observed := by
  rw [accepted_iff, ← TryCatchComposition.pass_iff]
  rfl

theorem string_pair :
    StringPair.Pass mode src ↔
      Accepted sys s StringPair.lex StringPair.parse mode src
        (StringPair.PairFlow.Complete mode) := by
  rw [accepted_iff, ← StringPair.PairFlow.pass_iff]
  rfl

theorem typed_relative :
    TypedRelative.Pass mode src ↔
      Accepted sys s TypedRelative.lexAll TypedRelative.parse mode src
        TypedRelativeComposition.Checked := by
  rw [accepted_iff, ← TypedRelativeComposition.pass_iff]
  rfl

theorem typed_change :
    TypedChange.Pass mode src ↔
      Accepted sys s TypedChange.lexAll TypedChange.parse mode src
        TypedChangeComposition.Checked := by
  rw [accepted_iff, ← TypedChangeComposition.pass_iff]
  rfl

theorem typed_change_kind :
    TypedChangeKind.Pass mode src ↔
      Accepted sys s TypedChangeKind.lexAll TypedChangeKind.parse mode src
        TypedChangeKindComposition.Checked := by
  rw [accepted_iff, ← TypedChangeKindComposition.pass_iff]
  rfl

theorem typed_change_length :
    TypedChangeLength.Pass mode src ↔
      Accepted sys s TypedChangeLength.lexAll TypedChangeLength.parse mode src
        TypedChangeLengthComposition.Checked := by
  rw [accepted_iff, ← TypedChangeLengthComposition.pass_iff]
  rfl

theorem typed_change_preserves :
    TypedChangePreserves.Pass mode src ↔
      Accepted sys s TypedChangePreserves.lexAll TypedChangePreserves.parse mode src
        TypedChangePreservesComposition.Checked := by
  rw [accepted_iff, ← TypedChangePreservesComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
