import FlowClassPlainSamples

/-! An empty IIFE returns undefined. With no match for “undefined” the
    real call returns the original string “a”. -/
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

set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

def immediateProgram : Program := ⟨.convert (.text [97]) true,.returned .undef,.datum (.text []),[98]⟩

def immediateSource := r#"if (new String("a").replace(function(){}(),"") !== "b") { throw new Test262Error("bad"); }"#

def immediateHeap : World := ((box [98]).allocate StringPatternPair.closure).2
def immediateCall : Invocation := ⟨.object idBox,.undef,.primitive (.text [])⟩

theorem immediate_read : parseSource immediateSource = some immediateProgram := by rfl
theorem immediate_fails : check immediateProgram = false := by rfl
theorem immediate_correct :
    check {immediateProgram with expected := [97]} = true := by rfl

theorem immediate_forged :
    validate immediateCall immediateHeap immediateProgram.expected = some true := by rfl

theorem immediate_slot :
    ReturnedSlot (box [97]) .undef .undef immediateHeap ∧
    ¬ Immediate (box [97]) .undef .undef immediateHeap := by
  exact ⟨(returned (box [98]) .undef).2,fun ok => cannot_change (returned_preserves ok).1 rfl⟩

theorem immediate_discrepancy :
    Accepted SlotVerified immediateSource ∧ ¬ Accepted Verified immediateSource := by
  apply rejected immediate_read immediate_fails
  refine ⟨immediateCall,immediateHeap,?_,validated immediate_forged⟩
  exact ⟨initial,frame,box [97],box [97],immediateHeap,.datum,forget_receiver received_a,
    selected,.returned immediate_slot.1,.datum,rfl⟩

end JsProof.Test262.StringReplacePlain.PlainFlow
