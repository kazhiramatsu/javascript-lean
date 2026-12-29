import Test262TypedCtorDetach
import Test262Reflexivity

/-!
Distinct faults, the conversion and detachment order, signed zero and view aliasing.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorBuffer
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open TypedArrays.Region (Fault Constructed)
open DataViews (Error)
open TypedCtorNew (Size)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedCtorBuffer.lexAll
#print axioms JsProof.Test262.TypedCtorBuffer.parse
#print axioms JsProof.Test262.TypedCtorBuffer.verify
#print axioms JsProof.Test262.TypedCtorBuffer.index_same
#print axioms JsProof.Test262.TypedCtorBuffer.Coercion.called
#print axioms JsProof.Test262.TypedCtorBuffer.Coercion.thrown
#print axioms JsProof.Test262.TypedCtorBuffer.coerce_iff
#print axioms JsProof.Test262.TypedCtorBuffer.Call.converted
#print axioms JsProof.Test262.TypedCtorBuffer.getters
#print axioms JsProof.Test262.TypedCtorBuffer.observable
#print axioms JsProof.Test262.TypedCtorBuffer.accepts_iff
#print axioms JsProof.Test262.TypedCtorBuffer.same_backing
#print axioms JsProof.Test262.TypedCtorBuffer.reaches_iff
#print axioms JsProof.Test262.TypedCtorBuffer.failed_iff
#print axioms JsProof.Test262.TypedCtorBuffer.performed_iff
#print axioms JsProof.Test262.TypedCtorBuffer.wide_subset
#print axioms JsProof.Test262.TypedCtorBuffer.roster_subset
#print axioms JsProof.Test262.TypedCtorBuffer.verified
#print axioms JsProof.Test262.TypedCtorBuffer.both
#print axioms JsProof.Test262.TypedCtorBuffer.passBoth
#print axioms JsProof.Objects.TypedArrays.Region.extent_iff
#print axioms JsProof.Objects.TypedArrays.Region.Extent.safe
#print axioms JsProof.Objects.TypedArrays.Region.finish_iff
#print axioms JsProof.Objects.TypedArrays.Region.after_iff
#print axioms JsProof.Objects.TypedArrays.Region.run_iff
#print axioms JsProof.Objects.TypedArrays.Region.Constructed.unique
#print axioms JsProof.Objects.TypedArrays.Region.Checked.valid
#print axioms JsProof.Objects.TypedArrays.Region.Constructed.valid
#print axioms JsProof.Objects.TypedArrays.Region.wrong_alignment
#print axioms JsProof.Objects.TypedArrays.Region.length_exception
#print axioms JsProof.Objects.TypedArrays.Region.post_conversion_detach
#print axioms JsProof.Test262.TypedCtorDetach.passBoth

def sample (host : Bool) (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any (check host)
  | _ => false

theorem aliasedViews : sample false "testWithTypedArrayConstructors(function(TA){var bpe=TA.BYTES_PER_ELEMENT;var buffer=new ArrayBuffer(4*bpe);var ta1=new TA(buffer,bpe,3);assert.sameValue(ta1.length,3);assert.sameValue(ta1.buffer,buffer);assert.sameValue(ta1.constructor,TA);assert.sameValue(Object.getPrototypeOf(ta1),TA.prototype);var ta2=new TA(buffer,bpe*2,1);assert.sameValue(ta2.length,1);assert.sameValue(ta2.buffer,buffer);assert.sameValue(ta2.constructor,TA);assert.sameValue(Object.getPrototypeOf(ta2),TA.prototype);},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.aliasedViews

theorem lateDetach : sample true "testWithBigIntTypedArrayConstructors(function(TA){var bpe=TA.BYTES_PER_ELEMENT;var buffer=new ArrayBuffer(4*bpe);var len={valueOf(){ $DETACHBUFFER(buffer); return bpe; }};assert.throws(TypeError,()=>new TA(buffer,0,len),'length detached');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.lateDetach

theorem missingHost : sample false "testWithBigIntTypedArrayConstructors(function(TA){var bpe=TA.BYTES_PER_ELEMENT;var buffer=new ArrayBuffer(4*bpe);var len={valueOf(){ $DETACHBUFFER(buffer); return bpe; }};assert.throws(TypeError,()=>new TA(buffer,0,len),'length detached');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.missingHost

theorem forbiddenDetach : sample true "testWithBigIntTypedArrayConstructors(function(TA){var bpe=TA.BYTES_PER_ELEMENT;var buffer=new SharedArrayBuffer(4*bpe);var len={valueOf(){ $DETACHBUFFER(buffer); return bpe; }};assert.throws(TypeError,()=>new TA(buffer,0,len),'length detached');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.forbiddenDetach

theorem alreadyDetached : sample true "testWithBigIntTypedArrayConstructors(function(TA){var bpe=TA.BYTES_PER_ELEMENT;var buffer=new ArrayBuffer(4*bpe);$DETACHBUFFER(buffer);var len={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,()=>new TA(buffer,0,len));},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.alreadyDetached

theorem alignmentPreempts : sample false "testWithBigIntTypedArrayConstructors(function(TA){var bpe=TA.BYTES_PER_ELEMENT;var buffer=new ArrayBuffer(4*bpe);var len={valueOf(){ throw new Test262Error(); }};assert.throws(RangeError,()=>new TA(buffer,3,len));},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.alignmentPreempts

theorem notAllMisaligned : sample false "testWithTypedArrayConstructors(function(TA){var bpe=TA.BYTES_PER_ELEMENT;var buffer=new ArrayBuffer(4*bpe);var len={valueOf(){ throw new Test262Error(); }};assert.throws(RangeError,()=>new TA(buffer,3,len));},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.notAllMisaligned

theorem positiveZero : sample false "testWithBigIntTypedArrayConstructors(function(TAConstructor){var typedArray=new TAConstructor(new SharedArrayBuffer(24),-0,1);assert.sameValue(typedArray.byteOffset,0);},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.positiveZero

theorem negativeZero : sample false "testWithBigIntTypedArrayConstructors(function(TAConstructor){var typedArray=new TAConstructor(new SharedArrayBuffer(24),-0,1);assert.sameValue(typedArray.byteOffset,-0);},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.negativeZero

theorem rangeBeforeNew : sample false "testWithBigIntTypedArrayConstructors(function(TA){assert.throws(RangeError,()=>new TA(-13));},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.rangeBeforeNew

theorem wrongOwner : sample false "testWithTypedArrayConstructors(function(TA){var bpe=TA.BYTES_PER_ELEMENT;var buffer=new ArrayBuffer(4*bpe);var ta1=new TA(buffer,bpe,3);assert.sameValue(ta1.length,3);assert.sameValue(ta1.buffer,buffer);assert.sameValue(ta1.constructor,TA);assert.sameValue(Object.getPrototypeOf(ta1),TA.prototype);var ta2=new TA(buffer,bpe*2,1);assert.sameValue(ta2.length,1);assert.sameValue(ta2.buffer,buffer);assert.sameValue(ta2.constructor,TA);assert.sameValue(Object.getPrototypeOf(ta1),TA.prototype);},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.wrongOwner

theorem wrongCount : sample false "testWithTypedArrayConstructors(function(TA){var bpe=TA.BYTES_PER_ELEMENT;var buffer=new ArrayBuffer(4*bpe);var ta1=new TA(buffer,bpe,3);assert.sameValue(ta1.length,2);assert.sameValue(ta1.buffer,buffer);assert.sameValue(ta1.constructor,TA);assert.sameValue(Object.getPrototypeOf(ta1),TA.prototype);var ta2=new TA(buffer,bpe*2,1);assert.sameValue(ta2.length,1);assert.sameValue(ta2.buffer,buffer);assert.sameValue(ta2.constructor,TA);assert.sameValue(Object.getPrototypeOf(ta2),TA.prototype);},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.wrongCount

theorem symbolBeforeGetter : sample false "var newTarget=function(){}.bind(null);Object.defineProperty(newTarget,'prototype',{get(){throw new Test262Error();},});testWithBigIntTypedArrayConstructors(function(TA){assert.throws(TypeError,()=>Reflect.construct(TA,[Symbol()],newTarget));},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.symbolBeforeGetter

theorem wrongError : sample false "var newTarget=function(){}.bind(null);Object.defineProperty(newTarget,'prototype',{get(){throw new Test262Error();},});testWithBigIntTypedArrayConstructors(function(TA){assert.throws(Test262Error,()=>Reflect.construct(TA,[Symbol()],newTarget));},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.wrongError

theorem unknownBinding : sample true "testWithBigIntTypedArrayConstructors(function(TA){var bpe=TA.BYTES_PER_ELEMENT;var buffer=new ArrayBuffer(4*bpe);var len={valueOf(){ $DETACHBUFFER(buffer); return bpe; }};assert.throws(TypeError,()=>new TA(buffer,0,other),'length detached');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.unknownBinding

theorem retLine : sample true "testWithBigIntTypedArrayConstructors(function(TA){var bpe=TA.BYTES_PER_ELEMENT;var buffer=new ArrayBuffer(4*bpe);var len={valueOf(){ $DETACHBUFFER(buffer); return\nbpe; }};assert.throws(TypeError,()=>new TA(buffer,0,len),'length detached');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.retLine

theorem undeclaredBuffer : sample false "testWithBigIntTypedArrayConstructors(function(TA){assert.throws(TypeError,()=>new TA(buffer));},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.undeclaredBuffer

theorem wideOnly : sample false "var buffer = new SharedArrayBuffer(5);testWithTypedArrayConstructors(function(TA){assert.throws(RangeError,function(){new TA(buffer,0,undefined);},'not divided');},floatArrayConstructors.concat([Int32Array,Int16Array,Uint32Array,Uint16Array]));" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.wideOnly

theorem wrongClass : sample false "var buffer = new SharedArrayBuffer(5);testWithTypedArrayConstructors(function(TA){assert.throws(TypeError,function(){new TA(buffer,0,undefined);},'not divided');},floatArrayConstructors.concat([Int32Array,Int16Array,Uint32Array,Uint16Array]));" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.wrongClass

theorem pastResizable : sample false "testWithBigIntTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var buffer=new ArrayBuffer(BPE,{maxByteLength:BPE});assert.throws(RangeError,()=>new TA(buffer,4*BPE));},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.pastResizable

theorem ignoredMax : sample false "testWithBigIntTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var buffer=new ArrayBuffer(BPE,{maxByteLength:1});assert.throws(RangeError,()=>new TA(buffer,4*BPE));},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.ignoredMax

theorem doubled : sample true "testWithBigIntTypedArrayConstructors(function(TA){var buffer = new ArrayBuffer(16);var len={valueOf(){ $DETACHBUFFER(buffer); return 1; }};assert.throws(TypeError,()=>new TA(buffer,0,len));assert.throws(TypeError,()=>new TA(buffer,0,len));},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorBuffer.doubled
end JsProof.Test262.TypedCtorBuffer
