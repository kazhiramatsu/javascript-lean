import Test262Reflexivity
import Test262TypedRABPrototype

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABPrototype.Checks
open Objects

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify

def source (k : String) := "const rab=CreateResizableArrayBuffer(5,6);const i8a=new Int8Array(rab,0,3); i8a.__proto__={0:'slot'};i8a[0]=7;assert.sameValue(i8a[0],7);assert(0 in i8a);rab.resize(" ++ k ++ "); assert.sameValue(i8a[0],undefined);assert(!(0 in i8a));"

example : accepts (source "2") = true := by kernel_rfl
example : accepts (source "3") = false := by kernel_rfl
example : accepts (source "0); f(") = false := by kernel_rfl
example : verify ⟨4,4,2,2,[],5,5,0⟩ = false := by kernel_rfl
example : verify ⟨4,4,2,1,[],5,7,0⟩ = false := by kernel_rfl

#print axioms JsProof.Test262.TypedRABPrototype.passBoth
#print axioms JsProof.Test262.TypedRABPrototype.installed
end JsProof.Test262.TypedRABPrototype.Checks
