import Test262Reflexivity
import Test262TypedRABSetTargetStage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABSetTarget.Checks
open Objects Values





def views : IteratorRegrow.Views :=
  ⟨⟨0,some 3⟩,⟨1,some 2⟩,⟨0,none⟩,⟨1,none⟩⟩


def tested : TypedRABSetTarget.Script :=
  ⟨⟨3,views⟩,[.call .offset (.array [30,45]) none .returns,.check [0,30,45],
    .call .trackingOffset (.array [1,2]) (some 1) .range,
    .resize 1,.call .fixed .proxy none .type,.check [0],
    .resize 3,.check [0,0,0]]⟩

example : Passed tested := sound (by kernel_rfl)
example : step views [0,0,0] (.call .offset (.array [1,2]) (some 1) .returns) =
    none := by kernel_rfl
example : step views [0,0,0] (.call .tracking (.array [1,2]) (some 1) .range) =
    none := by kernel_rfl
example : step views [] (.call .tracking (.array [0]) none .type) = none := by kernel_rfl
example : step views [] (.call .tracking (.array [0]) none .range) = some [] := by kernel_rfl
example : step views [0,0] (.call .offset .proxy none .range) = none := by kernel_rfl
example : step views [0,0,0] (.call .offset .proxy none .type) = none := by kernel_rfl
example : step views [1,2] (.call .tracking (.array [46]) none .returns) = none := by kernel_rfl
example : step views [0,0,0] (.call .offset (.array [45]) (some 1) .returns) =
    some [0,0,45] := by kernel_rfl
example : step views [5,6,7] (.check [5,6,8]) = none := by kernel_rfl

example : (readPiece "SetNumOrBigInt(lengthTrackingWithOffset,[1,2],0);").isSome = true :=
  by kernel_rfl
example : (readPiece "SetNumOrBigInt(fixedLength,[0,,0]);").isSome = false := by kernel_rfl
example : (readPiece "assert.throws(TypeError,()\n=>{SetNumOrBigInt(fixedLength,throwingProxy);});").isSome =
    false := by kernel_rfl
example : (readPiece "const throwingProxy=new Proxy({},{get(target,prop,receiver){throw\nnew Error('Called getter for '+prop);}});").isSome =
    false := by kernel_rfl

#print axioms JsProof.Test262.TypedRABSetTarget.Staged.passBoth
#print axioms JsProof.Test262.TypedRABSetTarget.Trap.interrupted
#print axioms JsProof.Test262.TypedRABSetTarget.Trap.length_is_different
#print axioms JsProof.Test262.TypedRABSetTarget.stops
#print axioms JsProof.Test262.TypedRABSetTarget.excessive
#print axioms JsProof.Test262.TypedRABSetTarget.Input.consume
#print axioms JsProof.Test262.TypedRABSetTarget.updated
end JsProof.Test262.TypedRABSetTarget.Checks
