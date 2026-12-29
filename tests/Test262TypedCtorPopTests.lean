import Test262Reflexivity
import Test262TypedCtorPop

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedCtorPop.Checks
open Objects

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify

def source := "let ArrayIteratorPrototype=Object.getPrototypeOf([].values());let values;ArrayIteratorPrototype.next=function(){let done=values.length===0;let value=values.pop();return {value,done};};testWithTypedArrayConstructors(function(TypedArray){values=[3,7];var ta=new TypedArray([55]);assert.sameValue(ta.length,2);assert.sameValue(ta[0],7);assert.sameValue(ta[1],3);},null,[\"passthrough\"]);"
example : accepts source = true := by kernel_rfl
example : verify ⟨[3,7],55,2,[3,7]⟩ = false := by kernel_rfl
example : verify ⟨[3,7],55,1,[55]⟩ = false := by kernel_rfl
example : verify ⟨[9,8,7,6],18,4,[6,7,8,9]⟩ = true := by kernel_rfl

#print axioms JsProof.Test262.TypedCtorPop.installed
#print axioms JsProof.Test262.TypedCtorPop.popped
#print axioms JsProof.Test262.TypedCtorPop.last_pop
#print axioms JsProof.Test262.TypedCtorPop.deleted
#print axioms JsProof.Test262.TypedCtorPop.resized
#print axioms JsProof.Test262.TypedCtorPop.passBoth
end JsProof.Test262.TypedCtorPop.Checks
