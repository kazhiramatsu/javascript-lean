import Test262Reflexivity
import Test262TypedRABSetSourceStage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABSetSource.Checks
open Objects Values





def views : IteratorRegrow.Views :=
  ⟨⟨0,some 3⟩,⟨1,some 2⟩,⟨0,none⟩,⟨1,none⟩⟩


def tested : TypedRABSetSource.Script :=
  ⟨⟨3,views⟩,3,[.transfer .offset (some 2) false,.check [0,0,2,3,0,0],
    .update (.resize 0),.transfer .offset none true,.transfer .tracking (some 6) false,
    .update (.resize 4),.transfer .trackingOffset none false,.check [0,0,0,3,0,0]]⟩

example : Passed tested := sound (by kernel_rfl)
example : step views ⟨[],initial⟩ (.transfer .offset none false) = none := by kernel_rfl
example : step views ⟨[],initial⟩ (.transfer .tracking none true) = none := by kernel_rfl
example : step views ⟨[1,2,3],initial⟩ (.transfer .fixed (some 4) false) = none := by kernel_rfl
example : step views ⟨[1,2,3],initial⟩ (.transfer .fixed (some 4) true) = none := by kernel_rfl
example : step views ⟨[],initial⟩ (.check [1,0,0,0,0,0]) = none := by kernel_rfl

example : (readPiece "SetNumOrBigInt(target,lengthTrackingWithOffset,0);").isSome = true :=
  by kernel_rfl
example : (readPiece "SetNumOrBigInt(target,target,0);").isSome = false := by kernel_rfl
example : (readPiece "SetNumOrBigInt(target,fixedLength,-1);").isSome = false := by kernel_rfl
example : (readPiece "assert.throws(TypeError,()\n=>{SetNumOrBigInt(target,fixedLength);});").isSome =
    false := by kernel_rfl
example : (readPiece "function IsBigIntTypedArray(ta){return\nta instanceof BigInt64Array||ta instanceof BigUint64Array;}").isSome =
    false := by kernel_rfl
#print axioms JsProof.Test262.TypedRABSetSource.Staged.passBoth
#print axioms JsProof.Test262.TypedRABSetSource.succeeded
#print axioms JsProof.Test262.TypedRABSetSource.refused
#print axioms JsProof.Test262.TypedRABSetSource.Dense.done
#print axioms JsProof.Test262.TypedRABSetSource.acquired
end JsProof.Test262.TypedRABSetSource.Checks
