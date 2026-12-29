import Test262Reflexivity
import Test262TypedRABOriginStage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABOrigin.Checks
open Objects Values





def views : IteratorRegrow.Views :=
  ⟨⟨0,some 3⟩,⟨1,some 2⟩,⟨0,none⟩,⟨1,none⟩⟩


def tested : TypedRABOrigin.Script :=
  ⟨⟨3,views⟩,[.update (.write 3),.construct .offset (some [2,3]),
    .update (.resize 0),.construct .offset none,.construct .tracking (some []),
    .update (.resize 4),.construct .trackingOffset (some [0,0,0])]⟩

example : Passed tested := sound (by kernel_rfl)
example : step views [] (.construct .offset (some [])) = none := by kernel_rfl
example : step views [] (.construct .tracking none) = none := by kernel_rfl
example : step views [1,2,3] (.construct .offset (some [1,2])) = none := by kernel_rfl
example : step views [1,2,3] (.update (.resize 9)) = none := by kernel_rfl

example : (readPiece "for(let i=0;i<3;++i){taFull[i]=MayNeedBigInt(taFull,i+1);}").isSome =
    true := by kernel_rfl
example : (readPiece "for(let i=0;i<3;++i){taFull[i]=MayNeedBigInt(taFull,i+2);}").isSome =
    false := by kernel_rfl
example : (readPiece "assert.throws(TypeError, ()\n=> { new targetCtor(lengthTracking); });").isSome =
    false := by kernel_rfl
example : (readPiece "rab.resize(5*targetCtor.BYTES_PER_ELEMENT);").isSome = false := by kernel_rfl
example : (readPiece "rab.resize(5*sourceCtor.BYTES_PER_ELEMENT);").isSome = true := by kernel_rfl
example : (readPiece "function IsBigIntTypedArray(ta){return\nta instanceof BigInt64Array||ta instanceof BigUint64Array;}").isSome =
    false := by kernel_rfl
#print axioms JsProof.Test262.TypedRABOrigin.Staged.passBoth
#print axioms JsProof.Test262.TypedRABOrigin.transfer
#print axioms JsProof.Test262.TypedRABOrigin.returned
end JsProof.Test262.TypedRABOrigin.Checks
