import FlowClassPlainFile
import FlowClassPlainImmediateGap
import FlowClassPlainFunctionGap

/-! Each changed receiver would pass the slot-only judgment. Both
    are excluded from traces. The correct result has a complete trace. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplacePlain.PlainFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Linear (effect sequence machine expectTrue Confirms)
open StringScripts (World State operations)
open StringScripts.StringFlow (Code V OutcomeCode)
open RegExpMatch.AccessFlow (checked check_effect resolves path path_effect)
open StringPatternBorrow (Frame initial)
open StringPatternOrder (receiver)
open RegExpIterator (globalId)
open PrimitiveHome (key)

theorem accepted_iff {src} : Accepted Complete src ↔ Accepted Verified src :=
  ⟨fun ⟨p,r,w⟩ => ⟨p,r,complete_iff.mp w⟩,fun ⟨p,r,w⟩ => ⟨p,r,complete_iff.mpr w⟩⟩

theorem immediate_boundary : Accepted SlotVerified immediateSource ∧
    ¬ Accepted Complete immediateSource ∧ Complete {immediateProgram with expected := [97]} :=
  ⟨immediate_discrepancy.1,fun ok => immediate_discrepancy.2 (accepted_iff.mp ok),
    check_iff.mpr immediate_correct⟩

theorem function_boundary : Accepted SlotVerified functionSource ∧
    ¬ Accepted Complete functionSource ∧ Complete {functionProgram with expected := [48,97,97]} :=
  ⟨function_discrepancy.1,fun ok => function_discrepancy.2 (accepted_iff.mp ok),
    check_iff.mpr function_correct⟩

end JsProof.Test262.StringReplacePlain.PlainFlow
