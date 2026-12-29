import Test262Reflexivity
import Test262TypedRABViewsStage

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABViews.Checks

open IteratorResize (written)
def views : IteratorRegrow.Views :=
  ⟨⟨0,some 2⟩,⟨1,some 1⟩,⟨0,none⟩,⟨1,none⟩⟩

def checked (kind : Shape) (n : Nat) (source : String) : Bool :=
  match read source with
  | some (.stmt (.observe q)) => test kind views (written n) q
  | _ => false

example : checked .entry 1 "assert.throws(TypeError,()=>{fixedLength.entries();});" = true := by kernel_rfl
example : checked .entry 1 "assert.throws(TypeError,()=>{Array.from(fixedLength.entries());});" = true := by kernel_rfl
example : checked .entry 1 "assert.throws(TypeError,()=>{Array.from(lengthTrackingWithOffset.entries());});" = false := by kernel_rfl
example : checked .entry 2 "assert.compareArray(ValuesFromTypedArrayEntries(fixedLength),[0,2]);" = true := by kernel_rfl
example : checked .key 2 "assert.compareArray(Array.from(fixedLength.keys()),[0,1]);" = true := by kernel_rfl
example : checked .key 2 "assert.compareArray(Array.from(fixedLength.keys()),[0,2]);" = false := by kernel_rfl
example : checked .key 1 "assert.compareArray(Array.from(fixedLength.keys()),[]);" = false := by kernel_rfl
example : checked .value 1 "assert.compareArray(IteratorToNumbers(lengthTrackingWithOffset.values()),[]);" = true := by kernel_rfl
example : checked .value 2 "assert.compareArray(IteratorToNumbers(fixedLength.values()),[0,2]);" = true := by kernel_rfl
example : checked .value 2 "assert.compareArray(IteratorToNumbers(fixedLength.keys()),[0,1]);" = false := by kernel_rfl
example : checked .value 1 "assert.throws(TypeError,()=>{fixedLength.values().next();});" = false := by kernel_rfl
example : (read "function IteratorToNumbers(iterator){let result=[];for(let value of iterator){result.push(Number(value));}return result;}").isSome = true := by kernel_rfl

#print axioms JsProof.Test262.TypedRABViews.rejected
#print axioms JsProof.Test262.TypedRABViews.inspected
#print axioms JsProof.Test262.TypedRABViews.sound
#print axioms JsProof.Test262.TypedRABViews.passBoth
#print axioms JsProof.Test262.TypedRABViews.Staged.passBoth
end JsProof.Test262.TypedRABViews.Checks
