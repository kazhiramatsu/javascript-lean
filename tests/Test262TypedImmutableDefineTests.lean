import Test262Reflexivity
import Test262TypedImmutableDefine

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedImmutableDefine.Checks
open Objects Values


def bitsOn : Mask := ⟨true,true,true,true⟩
def bitsOff : Mask := ⟨false,false,false,false⟩
def alt : Change := ⟨.text,false,false,false⟩
def neg : Change := ⟨.negative,false,false,false⟩

example : verify ⟨[.text [48],.text [55]],[54]⟩ = true := by kernel_rfl
example : verify ⟨[.text [50],.text [55]],[54]⟩ = false := by kernel_rfl
example : verify ⟨[.text [48],.text [55]],[45,48]⟩ = false := by kernel_rfl
example : (denied bitsOn).isEmpty = true := by kernel_rfl
example : (denied bitsOff).length = 23 := by kernel_rfl
example : Objects.Properties.validate false (some (TypedImmutableIndex.frozen (zero false)))
    (edited bitsOff neg false [54]) = none := result ..
example : Objects.Properties.validate false (some (TypedImmutableIndex.frozen (zero true)))
    (edited bitsOff alt true [54]) = none := result ..
example : (read "var badValues=['7', -1];").isNone = true := by kernel_rfl
example : (read "var badValues=['7', -0];").isSome = true := by kernel_rfl
example : (read "var badValues=['7', -0]; call();").isNone = true := by kernel_rfl
example : (read "var badValues=['7', -0n];").isNone = true := by kernel_rfl
example : (do
    let .ok t := lexAll "for(var k=0;k<2;k\n++){"
      | none
    TypedImmutableDefine.Read.loop "k" t) = none := by kernel_rfl
example : render [34,45,48,34] (code.seek [34,45,48,34] .posZero) = [45,48] := by kernel_rfl

#print axioms JsProof.Test262.TypedImmutableDefine.Staged.passBoth
#print axioms JsProof.Test262.TypedImmutableDefine.passBoth
#print axioms JsProof.Test262.TypedImmutableDefine.same_value
end JsProof.Test262.TypedImmutableDefine.Checks
