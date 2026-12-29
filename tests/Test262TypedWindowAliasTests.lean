import Test262TypedWindowAlias
import Test262Reflexivity

/-!
Short independent controls for ordinary keys, prototypes and aliasing.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowAlias
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedWindowAlias.write
#print axioms JsProof.Test262.TypedWindowAlias.updated
#print axioms JsProof.Test262.TypedWindowAlias.lane
#print axioms JsProof.Test262.TypedWindowAlias.alias_store
#print axioms JsProof.Test262.TypedWindowAlias.alias_load
#print axioms JsProof.Test262.TypedWindowAlias.mutations
#print axioms JsProof.Test262.TypedWindowAlias.created
#print axioms JsProof.Test262.TypedWindowAlias.absent
#print axioms JsProof.Test262.TypedWindowAlias.answered
#print axioms JsProof.Test262.TypedWindowAlias.executed
#print axioms JsProof.Test262.TypedWindowAlias.verified
#print axioms JsProof.Test262.TypedWindowAlias.passBoth

def probe (a : Area) (s : String) := match lexAll s with
  | .ok ts => (parse a ts).any (verify a)
  | _ => false

theorem copy : probe .own "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,4,5]));sample.foo=42;var result=sample.slice();assert.sameValue(result.hasOwnProperty('foo'),false);});" = true := by kernel_rfl
theorem windowed : probe .own "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([8n,10n,12n,14n,16n]));var result;sample.foo=42;result=sample.subarray(0);assert.sameValue(result.hasOwnProperty('foo'),false);});" = true := by kernel_rfl
theorem same : probe .values "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,4,5]));var result=sample.subarray(1);assert.sameValue(Object.getPrototypeOf(result),Object.getPrototypeOf(sample));assert.sameValue(result.constructor,sample.constructor);assert(result instanceof TA);assert(compareArray(sample,[3,4,5]));});" = true := by kernel_rfl
theorem aliasing : probe .values "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([8n,10n,12n,14n,16n]));var buffer=sample.buffer;var result=sample.subarray(1);assert.notSameValue(result,sample);assert.sameValue(result.buffer,sample.buffer);assert.sameValue(sample.buffer,buffer);sample[1]=9n;assert(compareArray(result,[9n,12n,14n,16n]));result[1]=11n;assert(compareArray(sample,[8n,9n,11n,14n,16n]));},null,null,['immutable']);" = true := by kernel_rfl
theorem copied : probe .own "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,4,5]));sample.foo=42;var result=sample.slice();assert.sameValue(result.hasOwnProperty('foo'),true);});" = false := by kernel_rfl
theorem different : probe .values "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,4,5]));var result=sample.subarray(1);assert.sameValue(Object.getPrototypeOf(result),Object.getPrototypeOf(sample));assert.sameValue(result.constructor,sample.constructor);assert(result instanceof TA);assert(compareArray(sample,[3,4,2]));});" = false := by kernel_rfl
theorem unchanged : probe .values "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([8n,10n,12n,14n,16n]));var buffer=sample.buffer;var result=sample.subarray(1);assert.notSameValue(result,sample);assert.sameValue(result.buffer,sample.buffer);assert.sameValue(sample.buffer,buffer);sample[1]=9n;assert(compareArray(result,[9n,12n,14n,16n]));result[1]=11n;assert(compareArray(sample,[8n,9n,12n,14n,16n]));},null,null,['immutable']);" = false := by kernel_rfl
theorem wrong_offset : probe .values "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([8n,10n,12n,14n,16n]));var buffer=sample.buffer;var result=sample.subarray(1);assert.notSameValue(result,sample);assert.sameValue(result.buffer,sample.buffer);assert.sameValue(sample.buffer,buffer);sample[1]=9n;assert(compareArray(result,[10n,9n,14n,16n]));result[1]=11n;assert(compareArray(sample,[8n,9n,11n,14n,16n]));},null,null,['immutable']);" = false := by kernel_rfl
theorem no_guard : probe .values "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([8n,10n,12n,14n,16n]));var buffer=sample.buffer;var result=sample.subarray(1);assert.notSameValue(result,sample);assert.sameValue(result.buffer,sample.buffer);assert.sameValue(sample.buffer,buffer);sample[1]=9n;assert(compareArray(result,[9n,12n,14n,16n]));result[1]=11n;assert(compareArray(sample,[8n,9n,11n,14n,16n]));});" = false := by kernel_rfl
theorem string_cell : probe .values "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,4,5]));var result=sample.subarray(1);assert.sameValue(Object.getPrototypeOf(result),Object.getPrototypeOf(sample));assert.sameValue(result.constructor,sample.constructor);assert(result instanceof TA);assert(compareArray(sample,[3,'4',5]));});" = false := by kernel_rfl

#print axioms JsProof.Test262.TypedWindowAlias.copy
#print axioms JsProof.Test262.TypedWindowAlias.windowed
#print axioms JsProof.Test262.TypedWindowAlias.same
#print axioms JsProof.Test262.TypedWindowAlias.aliasing
#print axioms JsProof.Test262.TypedWindowAlias.copied
#print axioms JsProof.Test262.TypedWindowAlias.different
#print axioms JsProof.Test262.TypedWindowAlias.unchanged
#print axioms JsProof.Test262.TypedWindowAlias.wrong_offset
#print axioms JsProof.Test262.TypedWindowAlias.no_guard
#print axioms JsProof.Test262.TypedWindowAlias.string_cell
end JsProof.Test262.TypedWindowAlias
