import JModelFiles
import FlowTryBindingsFile
import FlowTryScopeFile
import FlowTryScopeEvalFile
import FlowParameterScopeFile
import FlowClassRegExpStatementFile
import FlowClassRegExpTemplateFile
import FlowTrySwitchFile
import FlowSwitchMatchFile
import FlowSwitchScopeFile
import FlowSwitchScopeEvalFile
import FlowTypedSortFile
import FlowTypedReverseFile
import FlowTypedInPlaceLengthFile
import FlowTypedInPlaceSurfaceFile
import FlowTypedSortGateFile

/-!
Scope selection, match effects, thrown values and in-place updates.
Each projection retains the original grammar and the final observations.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.JSCert.Registered.Files
open Test262
variable {W Q R : Type} {sys : Flow.System W Q R} {s : W}
  {mode : Bool} {src : String}

theorem try_scope_eval :
    TryScopeEval.Pass mode src ↔
      mode = false ∧ Accepted sys s TryScopeEval.lex TryScopeEval.parse mode src
        TryScopeComposition.Observed := by
  rw [accepted_iff, ← TryScopeEvalComposition.pass_iff]
  rfl

theorem switch_scope_eval :
    SwitchScopeEval.Pass mode src ↔
      mode = false ∧ Accepted sys s SwitchScopeEval.lex SwitchScopeEval.parse mode src
        SwitchScopeComposition.Observed := by
  rw [accepted_iff, ← SwitchScopeEvalComposition.pass_iff]
  rfl

theorem reg_exp_statement :
    RegExpStatement.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpStatement.parse mode src
        (RegExpStatement.StatementFlow.Complete mode) := by
  rw [← RegExpStatement.StatementFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem reg_exp_template :
    RegExpTemplate.Pass mode src ↔ ∃ a b,
      Accepted sys s (RegExpUnicodeScan.lexCut a b) RegExpTemplate.parse mode src
        RegExpTemplate.TemplateFlow.Complete := by
  rw [← RegExpTemplate.TemplateFlow.pass_iff]
  exact exists_congr (fun a => exists_congr (fun b => accepted_iff.symm))

theorem typed_sort {area : TypedSort.Area} :
    TypedSort.Pass area mode src ↔
      Accepted sys s TypedSort.lexAll (TypedSort.parse area) mode src
        (TypedSortComposition.Checked area) := by
  rw [accepted_iff, ← TypedSortComposition.pass_iff]
  rfl

theorem typed_reverse {area : TypedReverse.Area} :
    TypedReverse.Pass area mode src ↔
      Accepted sys s TypedReverse.lexAll (TypedReverse.parse area) mode src
        (TypedReverseComposition.Checked area) := by
  rw [accepted_iff, ← TypedReverseComposition.pass_iff]
  rfl

theorem typed_in_place_length {area : TypedInPlaceLength.Area} :
    TypedInPlaceLength.Pass area mode src ↔
      Accepted sys s TypedInPlaceLength.lexAll (TypedInPlaceLength.parse area) mode src
        (TypedInPlaceLengthComposition.Checked area) := by
  rw [accepted_iff, ← TypedInPlaceLengthComposition.pass_iff]
  rfl

theorem typed_in_place_surface {area : TypedInPlaceSurface.Area} :
    TypedInPlaceSurface.Pass area mode src ↔
      Accepted sys s TypedInPlaceSurface.lexAll (TypedInPlaceSurface.parse area) mode src
        (TypedInPlaceSurfaceComposition.Checked area) := by
  rw [accepted_iff, ← TypedInPlaceSurfaceComposition.pass_iff]
  rfl

theorem try_bindings :
    TryBindings.Pass mode src ↔
      Accepted sys s TryBindings.lex TryBindings.parse mode src
        TryBindingsComposition.Observed := by
  rw [accepted_iff, ← TryBindingsComposition.pass_iff]
  rfl

theorem try_scope :
    TryScope.Pass mode src ↔
      Accepted sys s TryScope.lex TryScope.parse mode src
        TryScopeComposition.Observed := by
  rw [accepted_iff, ← TryScopeComposition.pass_iff]
  rfl

theorem try_switch :
    TrySwitch.Pass mode src ↔
      Accepted sys s TrySwitch.lex TrySwitch.parse mode src
        TrySwitchComposition.Observed := by
  rw [accepted_iff, ← TrySwitchComposition.pass_iff]
  rfl

theorem switch_match :
    SwitchMatch.Pass mode src ↔
      Accepted sys s SwitchMatch.lex SwitchMatch.parse mode src
        SwitchMatchComposition.Observed := by
  rw [accepted_iff, ← SwitchMatchComposition.pass_iff]
  rfl

theorem switch_scope :
    SwitchScope.Pass mode src ↔
      Accepted sys s SwitchScope.lex SwitchScope.parse mode src
        SwitchScopeComposition.Observed := by
  rw [accepted_iff, ← SwitchScopeComposition.pass_iff]
  rfl

theorem parameter_scope :
    ParameterScope.Pass mode src ↔
      Accepted sys s ParameterScope.lexAll ParameterScope.parse mode src
        ParameterScopeComposition.Success := by
  rw [accepted_iff, ← ParameterScopeComposition.pass_iff]
  rfl

theorem typed_sort_gate :
    TypedSortGate.Pass mode src ↔
      Accepted sys s TypedSortGate.lexAll TypedSortGate.parse mode src
        TypedSortGateComposition.Verified := by
  rw [accepted_iff, ← TypedSortGateComposition.pass_iff]
  rfl

end JsProof.JSCert.Registered.Files
