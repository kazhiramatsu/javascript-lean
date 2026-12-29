import Test262TypedSliceDetach
import Test262Reflexivity

/-!
Synthetic declarations. Change one conversion, count, identity or line break at a time.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSliceDetach.verified
#print axioms JsProof.Objects.TypedArrays.Window.reason
#print axioms JsProof.Objects.TypedArrays.Window.clipped_bounds
#print axioms JsProof.Test262.TypedSliceDetach.distinct_failures
#print axioms JsProof.Test262.TypedSliceDetach.skipped
#print axioms JsProof.Test262.TypedSliceDetach.bad_source
#print axioms JsProof.Test262.TypedSliceDetach.bad_result
#print axioms JsProof.Test262.TypedSliceDetach.arguments
#print axioms JsProof.Test262.TypedSliceDetach.ran
#print axioms JsProof.Test262.TypedSliceDetach.choice
#print axioms JsProof.Test262.TypedSliceDetach.passBoth

def probe (s : String) := match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem yes : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){let counter=0;let sample=new TA(makeCtorArg(1));sample.constructor={};sample.constructor[Symbol.species]=function(count){$DETACHBUFFER(sample.buffer);counter++;return new TA(makeCtorArg(count));};assert.throws(TypeError,function(){counter++;sample.slice();});assert.sameValue(counter,2);},null,null,['immutable']);" = true := by kernel_rfl
theorem alternate : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){let counter=0;var sample=new TA(makeCtorArg(1));sample.constructor={};sample.constructor[Symbol.species]=function(count){var other=TA===Int8Array?Int16Array:Int8Array;$DETACHBUFFER(sample.buffer);counter++;return new other(count);};assert.throws(TypeError,function(){counter++;sample.slice();});assert.sameValue(counter,2);},null,null,['immutable']);" = true := by kernel_rfl
theorem getter_only : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){let counter=0;let sample=new TA(makeCtorArg(1));Object.defineProperty(sample,'constructor',{get(){$DETACHBUFFER(sample.buffer);counter++;}});assert.throws(TypeError,function(){counter++;sample.slice();});assert.sameValue(counter,2);},null,null,['immutable']);" = true := by kernel_rfl
theorem invalid_target : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){let counter=0;let sample=new TA(makeCtorArg(1));sample.constructor={};sample.constructor[Symbol.species]=function(count){let other=new TA(count);$DETACHBUFFER(other.buffer);counter++;return other;};assert.throws(TypeError,function(){counter++;sample.slice();});assert.sameValue(counter,2);},null,null,['immutable']);" = true := by kernel_rfl
theorem cancel_pair : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){let counter=0;let sample,result,other;let ctor={};ctor[Symbol.species]=function(count){$DETACHBUFFER(sample.buffer);counter++;other=new TA(makeCtorArg(count));return other;};sample=new TA(makeCtorArg(0));sample.constructor=ctor;result=sample.slice();assert.sameValue(result.length,0);assert.notSameValue(result.buffer,sample.buffer);assert.sameValue(result,other);assert.sameValue(counter,1);sample=new TA(makeCtorArg(4));sample.constructor=ctor;result=sample.slice(1,1);assert.sameValue(result.length,0);assert.notSameValue(result.buffer,sample.buffer);assert.sameValue(result.constructor,TA);assert.sameValue(counter,2);},null,null,['immutable']);" = true := by kernel_rfl
theorem alternate_pair : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){let counter=0;let sample,result,Other,other;let ctor={};ctor[Symbol.species]=function(count){Other=TA===BigInt64Array?BigUint64Array:BigInt64Array;$DETACHBUFFER(sample.buffer);counter++;other=new Other(count);return other;};sample=new TA(makeCtorArg(0));sample.constructor=ctor;result=sample.slice();assert.sameValue(result.length,0);assert.notSameValue(result.buffer,sample.buffer);assert.sameValue(result.constructor,Other);assert.sameValue(result,other);assert.sameValue(counter,1);sample=new TA(makeCtorArg(4));sample.constructor=ctor;sample.slice(1,1);assert.sameValue(counter,2);},null,null,['immutable']);" = true := by kernel_rfl
theorem wrong_count : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){let counter=0;let sample=new TA(makeCtorArg(1));sample.constructor={};sample.constructor[Symbol.species]=function(count){$DETACHBUFFER(sample.buffer);counter++;return new TA(makeCtorArg(count));};assert.throws(TypeError,function(){counter++;sample.slice();});assert.sameValue(counter,1);},null,null,['immutable']);" = false := by kernel_rfl
theorem wrong_content : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){let counter=0;var sample=new TA(makeCtorArg(1));sample.constructor={};sample.constructor[Symbol.species]=function(count){var other=TA===Int8Array?BigInt64Array:Int8Array;$DETACHBUFFER(sample.buffer);counter++;return new other(count);};assert.throws(TypeError,function(){counter++;sample.slice();});assert.sameValue(counter,2);},null,null,['immutable']);" = false := by kernel_rfl
theorem same_buffer : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){let counter=0;let sample,result,other;let ctor={};ctor[Symbol.species]=function(count){$DETACHBUFFER(sample.buffer);counter++;other=new TA(makeCtorArg(count));return other;};sample=new TA(makeCtorArg(0));sample.constructor=ctor;result=sample.slice();assert.sameValue(result.length,0);assert.sameValue(result.buffer,sample.buffer);assert.sameValue(result,other);assert.sameValue(counter,1);sample=new TA(makeCtorArg(4));sample.constructor=ctor;result=sample.slice(1,1);assert.sameValue(result.length,0);assert.notSameValue(result.buffer,sample.buffer);assert.sameValue(result.constructor,TA);assert.sameValue(counter,2);},null,null,['immutable']);" = false := by kernel_rfl
theorem line_break : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){let counter=0;let sample=new TA(makeCtorArg(1));sample.constructor={};sample.constructor[Symbol.species]=function(count){$DETACHBUFFER(sample.buffer);counter++;return\nnew TA(makeCtorArg(count));};assert.throws(TypeError,function(){counter++;sample.slice();});assert.sameValue(counter,2);},null,null,['immutable']);" = false := by kernel_rfl



#print axioms JsProof.Test262.TypedSliceDetach.yes
#print axioms JsProof.Test262.TypedSliceDetach.alternate
#print axioms JsProof.Test262.TypedSliceDetach.getter_only
#print axioms JsProof.Test262.TypedSliceDetach.invalid_target
#print axioms JsProof.Test262.TypedSliceDetach.cancel_pair
#print axioms JsProof.Test262.TypedSliceDetach.alternate_pair
#print axioms JsProof.Test262.TypedSliceDetach.wrong_count
#print axioms JsProof.Test262.TypedSliceDetach.wrong_content
#print axioms JsProof.Test262.TypedSliceDetach.same_buffer
#print axioms JsProof.Test262.TypedSliceDetach.line_break
end JsProof.Test262.TypedSliceDetach
