import FlowClassPlainSamples

/-! An inline callback sees a forged receiver value under the old slots.
    The real call inserts “0a” before “a”, so “0bb” is incorrect. -/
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

def functionProgram : Program := ⟨.convert (.text [97]) true,.value (.text []),.inline .joined,[48,98,98]⟩

def functionSource := r#"if (new String("a").replace("",function(m,i,s){return m+i+s;}) !== "0bb") { throw new Test262Error("bad"); }"#

def functionHeap : World := (allocate (box [98]) "").2
def functionCall : Invocation := ⟨.object idBox,.primitive (.text []),.closure (idBox+1) .joined⟩

theorem function_read : parseSource functionSource = some functionProgram := by rfl
theorem function_fails : check functionProgram = false := by decide +kernel
theorem function_correct :
    check {functionProgram with expected := [48,97,97]} = true := by decide +kernel

theorem function_forged :
    validate functionCall functionHeap functionProgram.expected = some true := by decide +kernel

theorem function_slot :
    Slots (box [97]) "" (idBox+1) functionHeap ∧
    ¬ Allocated (box [97]) "" (idBox+1) functionHeap := by
  exact ⟨(allocated (box [98]) "").2,fun ok => cannot_change (preserves ok).1 rfl⟩

theorem function_discrepancy :
    Accepted SlotVerified functionSource ∧ ¬ Accepted Verified functionSource := by
  apply rejected function_read function_fails
  refine ⟨functionCall,functionHeap,?_,validated function_forged⟩
  exact ⟨initial,frame,box [97],box [97],box [97],.inline,forget_receiver received_a,
    selected,.value,.inline function_slot.1,rfl⟩

end JsProof.Test262.StringReplacePlain.PlainFlow
