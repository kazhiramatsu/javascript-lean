import Test262TypedCtorNew
import Test262Reflexivity

/-!
Distinguish omitted NewTarget, successful initialization, protected donors and byte lengths.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorNew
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

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedCtorNew.lexAll
#print axioms JsProof.Test262.TypedCtorNew.parse
#print axioms JsProof.Test262.TypedCtorNew.verify
#print axioms JsProof.Test262.TypedCtorNew.placed
#print axioms JsProof.Test262.TypedCtorNew.nodes
#print axioms JsProof.Test262.TypedCtorNew.projected
#print axioms JsProof.Test262.TypedCtorNew.closed
#print axioms JsProof.Test262.TypedCtorNew.fresh_after_closed
#print axioms JsProof.Test262.TypedCtorNew.record_reads
#print axioms JsProof.Test262.TypedCtorNew.indexed
#print axioms JsProof.Test262.TypedCtorNew.dense
#print axioms JsProof.Test262.TypedCtorNew.Source.length
#print axioms JsProof.Test262.TypedCtorNew.Source.allocated
#print axioms JsProof.Test262.TypedCtorNew.options_match
#print axioms JsProof.Test262.TypedCtorNew.Source.stored
#print axioms JsProof.Test262.TypedCtorNew.made
#print axioms JsProof.Test262.TypedCtorNew.lengths
#print axioms JsProof.Test262.TypedCtorNew.Made.columns
#print axioms JsProof.Test262.TypedCtorNew.Made.getters
#print axioms JsProof.Test262.TypedCtorNew.matchesPost
#print axioms JsProof.Test262.TypedCtorNew.factory_ready
#print axioms JsProof.Test262.TypedCtorNew.Actual.prepared
#print axioms JsProof.Test262.TypedCtorNew.rejected
#print axioms JsProof.Test262.TypedCtorNew.executed
#print axioms JsProof.Test262.TypedCtorNew.completed
#print axioms JsProof.Test262.TypedCtorNew.ordered
#print axioms JsProof.Test262.TypedCtorNew.verified
#print axioms JsProof.Test262.TypedCtorNew.passBoth
#print axioms JsProof.Objects.TypedArrays.Extensibility.fixed_iff
#print axioms JsProof.Objects.TypedArrays.Extensibility.attempted
#print axioms JsProof.Objects.TypedArrays.Extensibility.succeeded
#print axioms JsProof.Objects.TypedArrays.Extensibility.open_fresh
#print axioms JsProof.Objects.TypedArrays.Entry.gate_iff
#print axioms JsProof.Objects.TypedArrays.Entry.Enter.unique
#print axioms JsProof.Objects.TypedArrays.Entry.early
#print axioms JsProof.Objects.TypedArrays.Entry.called
#print axioms JsProof.Objects.TypedArrays.Entry.bound

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem donors : sample "var typedArraySample1=new Int8Array();var typedArraySample2=new Int8Array();Object.preventExtensions(typedArraySample2);testWithTypedArrayConstructors(function(TA){var sample1=new TA(typedArraySample1);assert(Object.isExtensible(sample1),'new object');var sample2=new TA(typedArraySample2);assert(Object.isExtensible(sample2),'new object');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.donors

theorem paired : sample "testWithTypedArrayConstructors(function(TA){var bpe=TA.BYTES_PER_ELEMENT;var buffer1=new SharedArrayBuffer(bpe*6);var ta1=new TA(buffer1);assert.sameValue(ta1.length,6,'x');assert.sameValue(ta1.buffer,buffer1,'x');assert.sameValue(ta1.constructor,TA,'x');assert.sameValue(Object.getPrototypeOf(ta1),TA.prototype,'x');var buffer2=new ArrayBuffer(0);var ta2=new TA(buffer2);assert.sameValue(ta2.length,0,'x');assert.sameValue(ta2.buffer,buffer2,'x');assert.sameValue(ta2.constructor,TA,'x');assert.sameValue(Object.getPrototypeOf(ta2),TA.prototype,'x');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.paired

theorem numeric : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(6));assert.sameValue(typedArray.length,6,'x');assert.sameValue(typedArray.constructor,TA,'x');assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype,'x');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.numeric

theorem literal : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg([3n,6n]));assert.sameValue(typedArray.length,2,'x');assert.sameValue(typedArray[0],3n,'x');assert.sameValue(typedArray[1],6n,'x');assert.sameValue(typedArray.constructor,TA,'x');assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype,'x');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.literal

theorem zeros : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var subject=new TA(makeCtorArg(6));assert.sameValue(subject[0],0n);assert.sameValue(subject[1],0n);assert.sameValue(subject[2],0n);assert.sameValue(subject[3],0n);assert.sameValue(subject[4],0n);assert.sameValue(subject[5],0n);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.zeros

theorem object : sample "testWithBigIntTypedArrayConstructors(function(TA){var obj={'0':1n,'1':2n,'2':4n,length:3};var sample=new TA(obj);assert(Object.isExtensible(sample),'new object');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.object

theorem outer : sample "var obj=[5,9];testWithTypedArrayConstructors(function(TA){var typedArray=new TA(obj);assert.sameValue(typedArray.length,2,'x');assert.sameValue(typedArray[0],5,'x');assert.sameValue(typedArray[1],9,'x');assert.sameValue(typedArray.constructor,TA,'x');assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype,'x');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.outer

theorem withoutNew : sample "testWithTypedArrayConstructors(function(TA){var buffer=new ArrayBuffer(3);assert.throws(TypeError,function(){TA(buffer);},'must use new');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.withoutNew

theorem missingBeforeConversion : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){assert.throws(TypeError,function(){TA(makeCtorArg(1));},'must use new');assert.throws(TypeError,function(){TA(Infinity);},'must use new');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.missingBeforeConversion

theorem missingWithObject : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){assert.throws(TypeError,function(){TA({});},'must use new');assert.throws(TypeError,function(){TA(makeCtorArg([]));},'must use new');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.missingWithObject

theorem afterCreation : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(3));assert.throws(TypeError,function(){TA(typedArray);},'must use new');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.afterCreation

theorem badDonor : sample "var typedArraySample1=new Int8Array();var typedArraySample2=new Int8Array();Object.preventExtensions(typedArraySample2);testWithTypedArrayConstructors(function(TA){var sample1=new TA(typedArraySample1);assert(Object.isExtensible(sample1),'new object');var sample2=new TA(typedArraySample1);assert(Object.isExtensible(sample2),'new object');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.badDonor

theorem typedMismatch : sample "testWithTypedArrayConstructors(function(TA){var obj={'0':0n,'1':1n,'2':2n,length:3};var sample=new TA(obj);assert(Object.isExtensible(sample),'new object');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.typedMismatch

theorem uneven : sample "testWithTypedArrayConstructors(function(TA){var buffer=new ArrayBuffer(3);var sample=new TA(buffer);assert(Object.isExtensible(sample),'new object');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.uneven

theorem wrongLength : sample "testWithTypedArrayConstructors(function(TA){var typedArray=new TA();assert.sameValue(typedArray.length,1,'x');assert.sameValue(typedArray.constructor,TA,'x');assert.sameValue(Object.getPrototypeOf(typedArray),TA.prototype,'x');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.wrongLength

theorem wrongIdentity : sample "testWithTypedArrayConstructors(function(TA){var bpe=TA.BYTES_PER_ELEMENT;var buffer1=new SharedArrayBuffer(bpe*6);var ta1=new TA(buffer1);assert.sameValue(ta1.length,6,'x');assert.sameValue(ta1.buffer,buffer1,'x');assert.sameValue(ta1.constructor,TA,'x');assert.sameValue(Object.getPrototypeOf(ta1),TA.prototype,'x');var buffer2=new ArrayBuffer(0);var ta2=new TA(buffer2);assert.sameValue(ta2.length,0,'x');assert.sameValue(ta2.buffer,buffer1,'x');assert.sameValue(ta2.constructor,TA,'x');assert.sameValue(Object.getPrototypeOf(ta2),TA.prototype,'x');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.wrongIdentity

theorem negativeZero : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var subject=new TA(makeCtorArg(4));assert.sameValue(subject[0],-0);assert.sameValue(subject[1],-0);assert.sameValue(subject[2],-0);assert.sameValue(subject[3],-0);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.negativeZero

theorem incorrectCall : sample "testWithTypedArrayConstructors(function(TA){assert.throws(TypeError,function(){new TA();},'must use new');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.incorrectCall

theorem unvisited : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var subject=new TA(makeCtorArg(3));assert.sameValue(subject[0],0n);assert.sameValue(subject[2],0n);assert.sameValue(subject[2],0n);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.unvisited

theorem trailing : sample "testWithTypedArrayConstructors(function(TA){var sample=new TA();assert(Object.isExtensible(sample),'new object');},null,['passthrough']);test();" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCtorNew.trailing
end JsProof.Test262.TypedCtorNew
