import Test262TypedFilterCut
import Test262Reflexivity

/-!
Synthetic callback, branch, conversion, precondition and phase controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFilterCut
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedFilterCut.TypedColumn.Writes.unwritten
#print axioms JsProof.Test262.TypedFilterCut.Abrupt.destination
#print axioms JsProof.Test262.TypedFilterCut.trace
#print axioms JsProof.Test262.TypedFilterCut.seen
#print axioms JsProof.Test262.TypedFilterCut.finished
#print axioms JsProof.Test262.TypedFilterCut.interrupted
#print axioms JsProof.Test262.TypedFilterCut.verified
#print axioms JsProof.Test262.TypedFilterCut.passBoth

def probe (a : Area) (s : String) := match lexAll s with
  | .ok ts => (parse a ts).any (verify a)
  | _ => false

theorem floats : probe .detach "testWithTypedArrayConstructors(function(TA,makeCtorArg){var loops=0;var sample=new TA(makeCtorArg(2));var result=sample.filter(function(value,index){if(loops===0){assert.sameValue(value,0,'entry');$DETACHBUFFER(sample.buffer);}else{assert.sameValue(value,undefined,'after cut '+index);}loops++;return true;});assert.sameValue(loops,2,'seen');var converted=isFloatTypedArrayConstructor(TA)?NaN:0;assert.compareArray(result,[0,converted]);},null,null,['immutable']);" = true := by kernel_rfl
theorem skip : probe .detach "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var loops=0;var sample=new TA(makeCtorArg(2));var result=sample.filter(function(value,index){var flag=true;if(loops===0){assert.sameValue(value,0n,'entry');$DETACHBUFFER(sample.buffer);}else{assert.sameValue(value,undefined,'after cut '+index);flag=false;}loops++;return flag;});assert.sameValue(loops,2,'seen');assert.compareArray(result,[0n]);},null,null,['immutable']);" = true := by kernel_rfl
theorem retained : probe .draftDetach "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1n,2n,3n]));var calls=0;assert.throws(TypeError,function(){sample.filter(function(value,index,array){assert.sameValue(index,calls,'counter');assert.sameValue(array,sample,'receiver');if(calls===0){assert.sameValue(value,1n,'entry');$DETACHBUFFER(sample.buffer);}else{assert.sameValue(value,undefined,'after cut '+index);}calls++;return true;});});assert.sameValue(calls,3);},null,null,['immutable']);" = true := by kernel_rfl
theorem tracked : probe .draftShrink "testWithBigIntTypedArrayConstructors(function(TA){[false,true].forEach(function(fixedLength){var buffer=new ArrayBuffer(3*TA.BYTES_PER_ELEMENT,{maxByteLength:3*TA.BYTES_PER_ELEMENT});var sample=fixedLength?new TA(buffer,0,3):new TA(buffer);sample[0]=1n;sample[1]=2n;sample[2]=3n;var calls=0;assert.throws(TypeError,function(){sample.filter(function(value,index,array){assert.sameValue(index,calls,'counter');assert.sameValue(array,sample,'receiver');if(calls===0){assert.sameValue(value,1n,'entry');buffer.resize(TA.BYTES_PER_ELEMENT);}else{assert.sameValue(value,undefined,'after cut '+index);}calls++;return true;});});assert.sameValue(calls,3);});},null,['passthrough']);" = true := by kernel_rfl
theorem stops : probe .detach "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var loops=0;var sample=new TA(makeCtorArg(2));var result=sample.filter(function(value,index){var flag=true;if(loops===0){assert.sameValue(value,0n,'entry');$DETACHBUFFER(sample.buffer);}else{assert.sameValue(value,undefined,'after cut '+index);flag=false;}loops++;return flag;});assert.sameValue(loops,1,'seen');assert.compareArray(result,[0n]);},null,null,['immutable']);" = false := by kernel_rfl
theorem wrongFloat : probe .detach "testWithTypedArrayConstructors(function(TA,makeCtorArg){var loops=0;var sample=new TA(makeCtorArg(2));var result=sample.filter(function(value,index){if(loops===0){assert.sameValue(value,0,'entry');$DETACHBUFFER(sample.buffer);}else{assert.sameValue(value,undefined,'after cut '+index);}loops++;return true;});assert.sameValue(loops,2,'seen');var converted=isFloatTypedArrayConstructor(TA)?1:0;assert.compareArray(result,[0,converted]);},null,null,['immutable']);" = false := by kernel_rfl
theorem wrongFilter : probe .detach "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var loops=0;var sample=new TA(makeCtorArg(2));var result=sample.filter(function(value,index){var flag=true;if(loops===0){assert.sameValue(value,0n,'entry');$DETACHBUFFER(sample.buffer);}else{assert.sameValue(value,undefined,'after cut '+index);flag=false;}loops++;return true;});assert.sameValue(loops,2,'seen');assert.compareArray(result,[0n]);},null,null,['immutable']);" = false := by kernel_rfl
theorem wrongInput : probe .draftDetach "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1n,4n,3n]));var calls=0;assert.throws(TypeError,function(){sample.filter(function(value,index,array){assert.sameValue(index,calls,'counter');assert.sameValue(array,sample,'receiver');if(calls===0){assert.sameValue(value,1n,'entry');$DETACHBUFFER(sample.buffer);}else{assert.sameValue(value,undefined,'after cut '+index);}calls++;return true;});});assert.sameValue(calls,3);},null,null,['immutable']);" = false := by kernel_rfl
theorem wrongArea : probe .draftDetach "testWithBigIntTypedArrayConstructors(function(TA){[false,true].forEach(function(fixedLength){var buffer=new ArrayBuffer(3*TA.BYTES_PER_ELEMENT,{maxByteLength:3*TA.BYTES_PER_ELEMENT});var sample=fixedLength?new TA(buffer,0,3):new TA(buffer);sample[0]=1n;sample[1]=2n;sample[2]=3n;var calls=0;assert.throws(TypeError,function(){sample.filter(function(value,index,array){assert.sameValue(index,calls,'counter');assert.sameValue(array,sample,'receiver');if(calls===0){assert.sameValue(value,1n,'entry');buffer.resize(TA.BYTES_PER_ELEMENT);}else{assert.sameValue(value,undefined,'after cut '+index);}calls++;return true;});});assert.sameValue(calls,3);});},null,['passthrough']);" = false := by kernel_rfl
theorem wrongReceiver : probe .draftShrink "testWithBigIntTypedArrayConstructors(function(TA){[false,true].forEach(function(fixedLength){var buffer=new ArrayBuffer(3*TA.BYTES_PER_ELEMENT,{maxByteLength:3*TA.BYTES_PER_ELEMENT});var sample=fixedLength?new TA(buffer,0,3):new TA(buffer);sample[0]=1n;sample[1]=2n;sample[2]=3n;var calls=0;assert.throws(TypeError,function(){sample.filter(function(value,index,array){assert.sameValue(index,calls,'counter');assert.sameValue(array,buffer,'receiver');if(calls===0){assert.sameValue(value,1n,'entry');buffer.resize(TA.BYTES_PER_ELEMENT);}else{assert.sameValue(value,undefined,'after cut '+index);}calls++;return true;});});assert.sameValue(calls,3);});},null,['passthrough']);" = false := by kernel_rfl



#print axioms JsProof.Test262.TypedFilterCut.floats
#print axioms JsProof.Test262.TypedFilterCut.skip
#print axioms JsProof.Test262.TypedFilterCut.retained
#print axioms JsProof.Test262.TypedFilterCut.tracked
#print axioms JsProof.Test262.TypedFilterCut.stops
#print axioms JsProof.Test262.TypedFilterCut.wrongFloat
#print axioms JsProof.Test262.TypedFilterCut.wrongFilter
#print axioms JsProof.Test262.TypedFilterCut.wrongInput
#print axioms JsProof.Test262.TypedFilterCut.wrongArea
#print axioms JsProof.Test262.TypedFilterCut.wrongReceiver
end JsProof.Test262.TypedFilterCut
