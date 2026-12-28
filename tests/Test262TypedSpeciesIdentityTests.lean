import Test262TypedSpeciesIdentity
import Test262Reflexivity

/-!
Custom destination references and byte-level suffix checks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesIdentity
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrays.Species (Arguments Produced)
open TypedArrayStates (Layout)
open TypedArrayFamily (Family)
open TypedCallback (Parts compatible)
open TypedCallback.Read (nat create)
open SpeciesConstructor (ctorKey Selected)
open TypedArrays (Witness)
open TypedSpecies (Input Memory Edit Site Failure Changed Began Complete request kept
  sourceBuffer outputBuffer resultId original selection initial)
open TypedSpecies.Read (ctor box species define input literal endAll endPass)
open TypedArrays.Species (Sufficient)
open TypedSpecies (customId symbol)
open TypedArraySetup (tracks)
open TypedArrays.Species (number)
open TypedSpeciesRegionArgs (capture stored installed)
open TypedSpeciesDefault (fresh fresh_length emit produced transferable Writes returned)
open DataViews (Bytes zeros)
open TypedSpeciesCount (Operation Body Applied image computed collected Collected Created
  callArgs map_length blank Copied copyWindow copied)
open TypedArrayIndex (Filled exactCell)
open TypedSpeciesRegionArgs (sliced sliced_length)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSpeciesIdentity.lexAll
#print axioms JsProof.Test262.TypedSpeciesIdentity.parse
#print axioms JsProof.Test262.TypedSpeciesIdentity.verify
#print axioms JsProof.Test262.TypedSpeciesIdentity.size
#print axioms JsProof.Test262.TypedSpeciesIdentity.drop_index
#print axioms JsProof.Test262.TypedSpeciesIdentity.slot
#print axioms JsProof.Test262.TypedSpeciesIdentity.after
#print axioms JsProof.Test262.TypedSpeciesIdentity.contents
#print axioms JsProof.Test262.TypedSpeciesIdentity.replaced
#print axioms JsProof.Test262.TypedSpeciesIdentity.packed
#print axioms JsProof.Test262.TypedSpeciesIdentity.observed_copy
#print axioms JsProof.Test262.TypedSpeciesIdentity.alias
#print axioms JsProof.Test262.TypedSpeciesIdentity.observed_view
#print axioms JsProof.Test262.TypedSpeciesIdentity.carry
#print axioms JsProof.Test262.TypedSpeciesIdentity.update
#print axioms JsProof.Test262.TypedSpeciesIdentity.producedResult
#print axioms JsProof.Test262.TypedSpeciesIdentity.written
#print axioms JsProof.Test262.TypedSpeciesIdentity.empty_minimum
#print axioms JsProof.Test262.TypedSpeciesIdentity.checked
#print axioms JsProof.Test262.TypedSpeciesIdentity.sound
#print axioms JsProof.Test262.TypedSpeciesIdentity.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem filterOwned : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3]));var otherTA=TA===Int8Array?Int16Array:Int8Array;var other=new otherTA([7,8,9]);var result;sample.constructor={};sample.constructor[Symbol.species]=function(){return other;};result=sample.filter(function(){});assert.sameValue(result,other);assert(compareArray(result,[7,8,9]));});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesIdentity.filterOwned

theorem filterAllocated : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3n,6n]));var calls=0;var other,result;sample.constructor={};sample.constructor[Symbol.species]=function(len){calls++;other=new TA(len);return other;};result=sample.filter(function(){return true;});assert.sameValue(calls,1);assert.sameValue(result,other);assert(compareArray(result,[3n,6n]));});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesIdentity.filterAllocated

theorem mapOwned : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3n]));var otherTA=TA===BigInt64Array?BigUint64Array:BigInt64Array;var other=new otherTA([7n,8n,9n]);var result;sample.constructor={};sample.constructor[Symbol.species]=function(){return other;};result=sample.map(function(a){return a+3n;});assert.sameValue(result,other);assert(compareArray(result,[6n,8n,9n]));});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesIdentity.mapOwned

theorem mapAllocated : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,6]));var calls=0;var other,result;sample.constructor={};sample.constructor[Symbol.species]=function(len){calls++;other=new TA(len);return other;};result=sample.map(function(a){return a+3;});assert.sameValue(calls,1);assert.sameValue(result,other);assert(compareArray(result,[6,9]));});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesIdentity.mapAllocated

theorem sliceOwned : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3]));var other=new Int8Array([7,8,9]);var result;sample.constructor={};sample.constructor[Symbol.species]=function(){return other;};result=sample.slice(0,0);assert.sameValue(result,other);assert(compareArray(result,[7,8,9]));});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesIdentity.sliceOwned

theorem sliceAllocated : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3n,6n]));var calls=0;var result;sample.constructor={};sample.constructor[Symbol.species]=function(count){calls++;return new TA(count);};result=sample.slice(1);assert.sameValue(calls,1);assert(compareArray(result,[6n]));});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesIdentity.sliceAllocated

theorem subarrayOwned : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3n]));var other=new BigInt64Array([7n,8n,9n]);var result;sample.constructor={};sample.constructor[Symbol.species]=function(){return other;};result=sample.subarray(0,0);assert.sameValue(result,other);assert(compareArray(result,[7n,8n,9n]));});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesIdentity.subarrayOwned

theorem subarrayAllocated : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,6]));var calls=0;var result;sample.constructor={};sample.constructor[Symbol.species]=function(buffer,offset,length){calls++;return new TA(buffer,offset,length);};result=sample.subarray(1);assert.sameValue(calls,1);assert(compareArray(result,[6]));});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesIdentity.subarrayAllocated

theorem mutatedTail : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3n]));var otherTA=TA===BigInt64Array?BigUint64Array:BigInt64Array;var other=new otherTA([7n,8n,9n]);var result;sample.constructor={};sample.constructor[Symbol.species]=function(){return other;};result=sample.map(function(a){return a+3n;});assert.sameValue(result,other);assert(compareArray(result,[6n,8n,1n]));});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesIdentity.mutatedTail

theorem wrongOrder : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3n,6n]));var calls=0;var result;sample.constructor={};sample.constructor[Symbol.species]=function(count){calls++;return new TA(count);};result=sample.slice(0);assert.sameValue(calls,1);assert(compareArray(result,[6n]));});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesIdentity.wrongOrder

theorem alteredCount : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,6]));var calls=0;var other,result;sample.constructor={};sample.constructor[Symbol.species]=function(len){calls++;other=new TA(len);return other;};result=sample.map(function(a){return a+3;});assert.sameValue(calls,2);assert.sameValue(result,other);assert(compareArray(result,[6,9]));});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesIdentity.alteredCount

theorem wrongBody : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,6]));var calls=0;var other,result;sample.constructor={};sample.constructor[Symbol.species]=function(len){calls++;other=new TA(len);return other;};result=sample.map(function(a){return a+8;});assert.sameValue(calls,1);assert.sameValue(result,other);assert(compareArray(result,[6,9]));});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesIdentity.wrongBody

theorem mixedContent : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,6]));var calls=0;var other,result;sample.constructor={};sample.constructor[Symbol.species]=function(len){calls++;other=new TA(len);return other;};result=sample.map(function(a){return a+3n;});assert.sameValue(calls,1);assert.sameValue(result,other);assert(compareArray(result,[6,9]));});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesIdentity.mixedContent

theorem compareString : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,6]));var calls=0;var other,result;sample.constructor={};sample.constructor[Symbol.species]=function(len){calls++;other=new TA(len);return other;};result=sample.map(function(a){return a+3;});assert.sameValue(calls,1);assert.sameValue(result,other);assert(compareArray(result,[\"6\",9]));});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesIdentity.compareString

theorem missingArg : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,6]));var calls=0;var result;sample.constructor={};sample.constructor[Symbol.species]=function(buffer,offset,length){calls++;return new TA(buffer,offset);};result=sample.subarray(1);assert.sameValue(calls,1);assert(compareArray(result,[6]));});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesIdentity.missingArg
end JsProof.Test262.TypedSpeciesIdentity
