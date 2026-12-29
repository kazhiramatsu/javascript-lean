import Test262TypedTransform
import Test262Reflexivity

/-!
Small independent controls for callback values, result ownership, counts and harness choice.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTransform
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedTransform.called
#print axioms JsProof.Test262.TypedTransform.maps
#print axioms JsProof.Test262.TypedTransform.filters
#print axioms JsProof.Test262.TypedTransform.accesses
#print axioms JsProof.Test262.TypedTransform.Projection.added
#print axioms JsProof.Test262.TypedTransform.Projection.same_kind
#print axioms JsProof.Test262.TypedTransform.complete
#print axioms JsProof.Test262.TypedTransform.executed
#print axioms JsProof.Test262.TypedTransform.verified
#print axioms JsProof.Test262.TypedTransform.passBoth

def probe (a : Area) (s : String) := match lexAll s with
  | .ok ts => (parse a ts).any (verify a)
  | _ => false

theorem product : probe .plain "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,2]));var result=sample.map(function(v){return v*2;});assert.sameValue(result[0],6);assert.sameValue(result[1],4);});" = true := by kernel_rfl
theorem threshold : probe .compare "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,1]));var result;result=sample.filter(function(){return true;});assert(compareArray(result,[5,1]));result=sample.filter(function(v){return v>1;});assert(compareArray(result,[5]));});" = true := by kernel_rfl
theorem empty : probe .plain "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));var result=sample.map(function(){});assert.notSameValue(result,sample);assert.sameValue(result.constructor,TA);assert(result instanceof TA,'ctor'+TA.name);assert.sameValue(Object.getPrototypeOf(result),Object.getPrototypeOf(sample));assert.sameValue(result.length,0);assert.notSameValue(result.buffer,sample.buffer);});" = true := by kernel_rfl
theorem silent : probe .plain "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5]));var bar=Symbol('1');sample.foo=42;sample[bar]=1;var result=sample.map(function(){return 0;});assert.sameValue(result.length,1);assert.sameValue(Object.getOwnPropertyDescriptor(result,'foo'),undefined);assert.sameValue(Object.getOwnPropertyDescriptor(result,bar),undefined);});" = true := by kernel_rfl
theorem nested : probe .compare "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2]));[{},[],Symbol('1')].forEach(function(val){var result=sample.filter(function(){return val;});assert(compareArray(result,sample),val);});});" = true := by kernel_rfl
theorem emptyOutput : probe .plain "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));[false,-0].forEach(function(val){var result=sample.filter(function(){return val;});assert.sameValue(result.length,0,val);});});" = true := by kernel_rfl
theorem wrongAnswer : probe .plain "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,2]));var result=sample.map(function(v){return v*2;});assert.sameValue(result[0],5);assert.sameValue(result[1],4);});" = false := by kernel_rfl
theorem wrongItems : probe .compare "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,1]));var result;result=sample.filter(function(){return true;});assert(compareArray(result,[5,1]));result=sample.filter(function(v){return v>5;});assert(compareArray(result,[5]));});" = false := by kernel_rfl
theorem wrongReceiver : probe .plain "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5]));var bar=Symbol('1');sample.foo=42;sample[bar]=1;var result=sample.map(function(){return 0;});assert.sameValue(result.length,1);assert.sameValue(Object.getOwnPropertyDescriptor(result,'foo'),undefined);assert.sameValue(Object.getOwnPropertyDescriptor(sample,bar),undefined);});" = false := by kernel_rfl
theorem wrongHarness : probe .compare "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));[false,-0].forEach(function(val){var result=sample.filter(function(){return val;});assert.sameValue(result.length,0,val);});});" = false := by kernel_rfl



#print axioms JsProof.Test262.TypedTransform.product
#print axioms JsProof.Test262.TypedTransform.threshold
#print axioms JsProof.Test262.TypedTransform.empty
#print axioms JsProof.Test262.TypedTransform.silent
#print axioms JsProof.Test262.TypedTransform.nested
#print axioms JsProof.Test262.TypedTransform.emptyOutput
#print axioms JsProof.Test262.TypedTransform.wrongAnswer
#print axioms JsProof.Test262.TypedTransform.wrongItems
#print axioms JsProof.Test262.TypedTransform.wrongReceiver
#print axioms JsProof.Test262.TypedTransform.wrongHarness
end JsProof.Test262.TypedTransform
