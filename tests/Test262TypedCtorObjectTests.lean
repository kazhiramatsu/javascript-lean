import Test262Reflexivity
import Test262TypedCtorObject

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedCtorObject.Checks
open Objects

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify

def cut := "testWithTypedArrayConstructors(function(TypedArray){let values=[14,{valueOf(){values.length=0;return 23;}},18];var ta=new TypedArray(values);assert.sameValue(ta.length,3);assert.sameValue(ta[0],14);assert.sameValue(ta[1],23);assert.sameValue(ta[2],18);},null,[\"passthrough\"]);"
def gen := "testWithBigIntTypedArrayConstructors(function(TA){var obj=(function*(){yield 19n;yield 22n;})();var typedArray=new TA(obj);assert.sameValue(typedArray.length,2);assert.sameValue(typedArray[0],19n);assert.sameValue(typedArray[1],22n);assert.sameValue(typedArray.constructor,TA);assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype);},null,[\"passthrough\"]);"
def wrongYield := "testWithBigIntTypedArrayConstructors(function(TA){var obj=(function*(){yield 19n;yield\n22n;})();var typedArray=new TA(obj);assert.sameValue(typedArray.length,2);assert.sameValue(typedArray[0],19n);assert.sameValue(typedArray[1],22n);assert.sameValue(typedArray.constructor,TA);assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype);},null,[\"passthrough\"]);"

example : accepts cut = true := by kernel_rfl
example : accepts gen = true := by kernel_rfl
example : accepts wrongYield = false := by kernel_rfl
example : parse (match lexAll gen with | .ok ts => ts | _ => []) =
    some ⟨.generator true (.big 19) (.big 22),2,[.big 19,.big 22]⟩ := by kernel_rfl
example : verify ⟨.arrayLike 8 49,2,[small 8,small 48]⟩ = false := by kernel_rfl
example : verify ⟨.arrayLike 8 49,2,[small 8,small 49]⟩ = true := by kernel_rfl

#print axioms JsProof.Test262.TypedCtorObject.passBoth
#print axioms JsProof.Test262.TypedCtorObject.positioned
#print axioms JsProof.Test262.TypedCtorObject.assigned
#print axioms JsProof.Test262.TypedCtorObject.yielded
#print axioms JsProof.Test262.TypedCtorObject.null_method
end JsProof.Test262.TypedCtorObject.Checks
