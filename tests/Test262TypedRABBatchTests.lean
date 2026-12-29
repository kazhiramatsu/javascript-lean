import Test262Reflexivity
import Test262TypedRABBatchStage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABBatch.Checks
open Objects Values





def views : IteratorRegrow.Views :=
  ⟨⟨0,some 3⟩,⟨1,some 2⟩,⟨0,none⟩,⟨1,none⟩⟩

def reverse : TypedRABBatch.Script :=
  ⟨⟨.reverse,3,views⟩,[.common .writeData,.direct .offset .reverse false,
    .common (.check .whole [number 0,number 4,number 2]),
    .common (.update (.resize 0)),.direct .offset .reverse true,
    .direct .tracking .reverse false,.common (.check .whole [])]⟩
where number (i : Nat) := Datum.number (.ofNat i)

example : Passed reverse := sound (by kernel_rfl)
example : step ⟨.reverse,3,views⟩ false [] (.direct .tracking .reverse true) = none :=
  by kernel_rfl
example : step ⟨.reverse,3,views⟩ true [] (.direct .trackingOffset .reverse false) = none :=
  by kernel_rfl
example : step ⟨.copy,3,views⟩ true [1,2,3,4] (.direct .trackingOffset (.copy 1 0 none) false) =
    some [1,2,2,3] := by kernel_rfl
example : step ⟨.copy,3,views⟩ false [1,2,3] (.direct .fixed (.copy 0 0 (some 2)) true) =
    none := by kernel_rfl
example : step ⟨.fill,3,views⟩ true [1,2,3] (.direct .offset (.fill 17 none) false) =
    some [1,17,17] := by kernel_rfl
example : step ⟨.fill,3,views⟩ false [1,2,3,4] (.direct .tracking (.fill 19 (some (2,5))) false) =
    some [1,2,19,19] := by kernel_rfl

example : (readPiece "fixedLength.copyWithin(2,1,2);").isSome = true := by kernel_rfl
example : (readPiece "assert.throws(TypeError, () => TypedArrayFillHelper(lengthTracking,7));").isSome =
    true := by kernel_rfl
example : (readPiece "assert.throws(TypeError, ()\n=> lengthTracking.reverse());").isSome =
    false := by kernel_rfl
example : (readPiece "Array.prototype.reverse.call(lengthTracking);").isSome = false := by kernel_rfl

#print axioms JsProof.Test262.TypedRABBatch.Staged.passBoth
#print axioms JsProof.Test262.TypedRABBatch.invoked
#print axioms JsProof.Test262.TypedRABBatch.copied
#print axioms JsProof.Test262.TypedRABBatch.exact_input
end JsProof.Test262.TypedRABBatch.Checks
