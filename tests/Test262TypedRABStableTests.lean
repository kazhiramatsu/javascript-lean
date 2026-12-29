import Test262Reflexivity
import Test262TypedRABStableStage

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABStable.Checks

open IteratorResize (written)
def ctx : IteratorStable.Context :=
  ⟨false,⟨⟨0,some 2⟩,⟨1,some 1⟩,⟨0,none⟩,⟨1,none⟩⟩,[.even,.pair]⟩

def observe (n : Nat) (raw : String) : Bool :=
  match read raw with
  | some (.stmt (.observe q)) => test ctx (written n) q
  | _ => false

-- Both views expose length 0. Only one can enter the callback machine.
example : observe 1 "assert.throws(TypeError,()=>{fixedLengthWithOffset.every(even);});" = true := by kernel_rfl
example : observe 1 "assert.throws(TypeError,()=>{lengthTrackingWithOffset.every(even);});" = false := by kernel_rfl
example : observe 1 "assert(lengthTrackingWithOffset.every(even));" = true := by kernel_rfl
example : observe 1 "assert(fixedLengthWithOffset.every(even));" = false := by kernel_rfl
example : observe 2 "assert(fixedLengthWithOffset.every(even));" = true := by kernel_rfl
example : observe 2 "assert(fixedLengthWithOffset.every(div3));" = false := by kernel_rfl

example : observe 3 "assert.sameValue(Number(lengthTracking.findLast(isTwoOrFour)),4);" = true := by kernel_rfl
example : observe 3 "assert.sameValue(lengthTracking.findLast(isTwoOrFour),4);" = false := by kernel_rfl
example : observe 3 "assert.sameValue(Number(fixedLength.findLast(isTwoOrFour)),4);" = false := by kernel_rfl
example : observe 1 "assert.sameValue(lengthTrackingWithOffset.findIndex(isTwoOrFour),-1);" = true := by kernel_rfl

example : (read "assert.throws(TypeError,()=>{fixedLength.every(even);throw 0;});").isNone = true := by kernel_rfl
example : (read "assert(Array.prototype.every.call(fixedLength,even));").isNone = true := by kernel_rfl
example : (read "function even(n){return\nNumber(n)%2==0;}").isNone = true := by kernel_rfl

#print axioms JsProof.Test262.TypedRABStable.invalid
#print axioms JsProof.Test262.TypedRABStable.completed
#print axioms JsProof.Test262.TypedRABStable.observed
#print axioms JsProof.Test262.TypedRABStable.inspected
#print axioms JsProof.Test262.TypedRABStable.sound
#print axioms JsProof.Test262.TypedRABStable.passBoth
#print axioms JsProof.Test262.TypedRABStable.Staged.passBoth

end JsProof.Test262.TypedRABStable.Checks
