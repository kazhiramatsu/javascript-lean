import Test262Reflexivity
import Test262TypedRABOffset

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABOffset.Checks
open Objects

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify

def source := "let rab=new ArrayBuffer(7,{maxByteLength:7}); let autoLength=new Int8Array(rab,2); let withLength=new Int8Array(rab,2,3);\nlet start={valueOf(){rab.resize(7);return 8;}};\nrab.resize(0);let resultAutoLength=autoLength.subarray(start);\nassert.sameValue(resultAutoLength.byteOffset,2);assert.sameValue(resultAutoLength.length,5);\nrab.resize(0);let resultWithLength=withLength.subarray(start);\nassert.sameValue(resultWithLength.byteOffset,2);assert.sameValue(resultWithLength.length,0);"
example : accepts source = true := by kernel_rfl
example : verify ⟨7,2,3,8,⟨0,5⟩,⟨2,0⟩⟩ = false := by kernel_rfl
example : verify ⟨7,2,3,8,⟨2,5⟩,⟨2,3⟩⟩ = false := by kernel_rfl
example : verify ⟨7,2,3,1,⟨3,4⟩,⟨3,2⟩⟩ = false := by kernel_rfl
example : verify ⟨7,2,6,1,⟨2,5⟩,⟨2,0⟩⟩ = false := by kernel_rfl
example : verify ⟨3,3,0,7,⟨3,0⟩,⟨3,0⟩⟩ = true := by kernel_rfl
example : (lexAll "return\n3;").toOption.isNone = true := by kernel_rfl

#print axioms JsProof.Test262.TypedRABOffset.captured
#print axioms JsProof.Test262.TypedRABOffset.result
#print axioms JsProof.Test262.TypedRABOffset.ResultView.project
#print axioms JsProof.Test262.TypedRABOffset.passBoth
end JsProof.Test262.TypedRABOffset.Checks
