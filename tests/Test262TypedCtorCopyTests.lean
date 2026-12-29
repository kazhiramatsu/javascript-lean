import Test262Reflexivity
import Test262TypedCtorCopy

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedCtorCopy.Checks
open Objects

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify

example : accepts "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var typedArray=new TA(sample);assert.sameValue(typedArray.length,2);assert.notSameValue(typedArray,sample);assert.notSameValue(typedArray.buffer,sample.buffer);assert.sameValue(typedArray.constructor,TA);assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype);});" = true := by kernel_rfl
example : accepts "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var typedArray=new TA(sample);assert.sameValue(typedArray.length,3);assert.notSameValue(typedArray,sample);assert.notSameValue(typedArray.buffer,sample.buffer);assert.sameValue(typedArray.constructor,TA);assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype);});" = false := by kernel_rfl
example : accepts "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var typedArray=new TA(2);assert.sameValue(typedArray.length,2);assert.notSameValue(typedArray,sample);assert.notSameValue(typedArray.buffer,sample.buffer);assert.sameValue(typedArray.constructor,TA);assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype);});" = false := by kernel_rfl
example : accepts "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));var ctor={};sample.buffer.constructor=ctor;ctor[Symbol.species]=undefined;var a=new TA(sample);assert.sameValue(Object.getPrototypeOf(a.buffer),ArrayBuffer.prototype);});" = true := by kernel_rfl
example : accepts "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));var ctor={};sample.buffer.constructor=ctor;ctor[Symbol.species]=TA;var a=new TA(sample);assert.sameValue(Object.getPrototypeOf(a.buffer),ArrayBuffer.prototype);});" = false := by kernel_rfl
example : accepts "var bigTypedArray;testWithBigIntTypedArrayConstructors(function(BTA,makeCtorArg){bigTypedArray=new BTA(makeCtorArg(0));testWithTypedArrayConstructors(function(TA,makeCtorArg){assert.throws(TypeError,function(){new TA(bigTypedArray);});});});" = true := by kernel_rfl
example : accepts "var bigTypedArray;testWithBigIntTypedArrayConstructors(function(BTA,makeCtorArg){bigTypedArray=new BTA(makeCtorArg(0));testWithTypedArrayConstructors(function(TA,makeCtorArg){assert.throws(RangeError,function(){new TA(bigTypedArray);});});});" = false := by kernel_rfl
example : accepts "testWithBigIntTypedArrayConstructors(function(TA){var OtherCtor=TA===BigInt64Array?BigUint64Array:BigInt64Array;var sample=new OtherCtor();var ctor={};sample.buffer.constructor=ctor;ctor[Symbol.species]=null;var a=new TA(sample);assert.sameValue(Object.getPrototypeOf(a.buffer),ArrayBuffer.prototype);},null,['passthrough']);" = true := by kernel_rfl
example : accepts "testWithBigIntTypedArrayConstructors(function(TA){var OtherCtor=TA==BigInt64Array?BigUint64Array:BigInt64Array;var sample=new OtherCtor();var ctor={};sample.buffer.constructor=ctor;ctor[Symbol.species]=null;var a=new TA(sample);assert.sameValue(Object.getPrototypeOf(a.buffer),ArrayBuffer.prototype);},null,['passthrough']);" = false := by kernel_rfl
example : accepts "var len=3;var typedArraySample=new Int8Array(len);testWithTypedArrayConstructors(function(TA){var typedArray=new TA(typedArraySample);assert.notSameValue(typedArray,typedArraySample);assert.sameValue(typedArray.length,len);assert.sameValue(typedArray.constructor,TA);assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype);},null,['passthrough']);" = true := by kernel_rfl

def src : TypedArrays.Witness := ⟨0,⟨.int8,1,0,some 2⟩,.live 2⟩

example : TypedArrays.Copy.plan src .int8 = .cloned 2 := by kernel_rfl
example : TypedArrays.Copy.plan src .float64 = .converted 2 := by kernel_rfl
example : TypedArrays.Copy.plan src .bigInt64 = .mismatch 16 := by kernel_rfl
example : TypedArrays.Copy.plan {src with capacity:=.live 1} .bigInt64 =
    .invalid := by kernel_rfl

#print axioms JsProof.Objects.TypedArrays.Copy.plan_iff
#print axioms JsProof.Objects.TypedArrays.Copy.normal
#print axioms JsProof.Objects.TypedArrays.Copy.rejects
#print axioms JsProof.Objects.TypedArrays.Copy.preserve
#print axioms JsProof.Test262.TypedCtorCopy.converted
#print axioms JsProof.Test262.TypedCtorCopy.copied
#print axioms JsProof.Test262.TypedCtorCopy.visible
#print axioms JsProof.Test262.TypedCtorCopy.installed
#print axioms JsProof.Test262.TypedCtorCopy.independent
#print axioms JsProof.Test262.TypedCtorCopy.defaultBuffer
#print axioms JsProof.Test262.TypedCtorCopy.prepared
#print axioms JsProof.Test262.TypedCtorCopy.verified
#print axioms JsProof.Test262.TypedCtorCopy.passBoth
end JsProof.Test262.TypedCtorCopy.Checks
