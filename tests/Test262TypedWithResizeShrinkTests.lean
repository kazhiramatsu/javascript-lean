import Test262TypedWithResize
import Test262Reflexivity

/-!
Separate contexts for the numeric and BigInt shrink controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

def probeShrink (a : Profile) (s : String) := match lexAll s with
  | .ok ts => (parse a ts).any (verify a)
  | _ => false

theorem lossy : probeShrink .shrink "testWithTypedArrayConstructors(function(TA){var buffer=new ArrayBuffer(3*TA.BYTES_PER_ELEMENT,{maxByteLength:5*TA.BYTES_PER_ELEMENT});var sample=new TA(buffer);sample[0]=4;sample[1]=3;sample[2]=2;var calls=0;var index={valueOf:function(){calls++;buffer.resize(TA.BYTES_PER_ELEMENT);return 0;}};var result=sample.with(index,8);var converted=isFloatTypedArrayConstructor(TA)?NaN:0;assert.compareArray(result,[8,converted,converted]);assert.sameValue(calls,1);assert.compareArray(sample,[4]);},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedWithResize.lossy
theorem staleSecond : probeShrink .shrink "testWithTypedArrayConstructors(function(TA){var buffer=new ArrayBuffer(3*TA.BYTES_PER_ELEMENT,{maxByteLength:5*TA.BYTES_PER_ELEMENT});var sample=new TA(buffer);sample[0]=4;sample[1]=3;sample[2]=2;var calls=0;var index={valueOf:function(){calls++;buffer.resize(TA.BYTES_PER_ELEMENT);return 0;}};var result=sample.with(index,8);var converted=isFloatTypedArrayConstructor(TA)?NaN:0;assert.compareArray(result,[8,3,converted]);assert.sameValue(calls,1);assert.compareArray(sample,[4]);},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWithResize.staleSecond
theorem bigMissing : probeShrink .draft "testWithBigIntTypedArrayConstructors(function(TA){var buffer=new ArrayBuffer(3*TA.BYTES_PER_ELEMENT,{maxByteLength:5*TA.BYTES_PER_ELEMENT});var sample=new TA(buffer);sample[0]=4n;sample[1]=3n;sample[2]=2n;var calls=0;var value={valueOf:function(){calls++;buffer.resize(TA.BYTES_PER_ELEMENT);return 7n;}};assert.throws(TypeError,function(){sample.with(0,value);});assert.sameValue(calls,1);assert.compareArray(sample,[4n]);},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedWithResize.bigMissing
theorem wrongEdition : probeShrink .shrink "testWithBigIntTypedArrayConstructors(function(TA){var buffer=new ArrayBuffer(3*TA.BYTES_PER_ELEMENT,{maxByteLength:5*TA.BYTES_PER_ELEMENT});var sample=new TA(buffer);sample[0]=4n;sample[1]=3n;sample[2]=2n;var calls=0;var value={valueOf:function(){calls++;buffer.resize(TA.BYTES_PER_ELEMENT);return 7n;}};assert.throws(TypeError,function(){sample.with(0,value);});assert.sameValue(calls,1);assert.compareArray(sample,[4n]);},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWithResize.wrongEdition
end JsProof.Test262.TypedWithResize
