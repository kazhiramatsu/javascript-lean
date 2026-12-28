import Test262TypedSpeciesDefault
import Test262Reflexivity

/-!
Default selection, getter effects and codec validation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesDefault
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
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSpeciesDefault.lexAll
#print axioms JsProof.Test262.TypedSpeciesDefault.parse
#print axioms JsProof.Test262.TypedSpeciesDefault.verify
#print axioms JsProof.Test262.TypedSpeciesDefault.valid_result
#print axioms JsProof.Test262.TypedSpeciesDefault.produced
#print axioms JsProof.Test262.TypedSpeciesDefault.fresh_length
#print axioms JsProof.Test262.TypedSpeciesDefault.native_shape
#print axioms JsProof.Test262.TypedSpeciesDefault.enough
#print axioms JsProof.Test262.TypedSpeciesDefault.distinct
#print axioms JsProof.Test262.TypedSpeciesDefault.writes
#print axioms JsProof.Test262.TypedSpeciesDefault.copied
#print axioms JsProof.Test262.TypedSpeciesDefault.uniform
#print axioms JsProof.Test262.TypedSpeciesDefault.mapping
#print axioms JsProof.Test262.TypedSpeciesDefault.transferred
#print axioms JsProof.Test262.TypedSpeciesDefault.initialized
#print axioms JsProof.Test262.TypedSpeciesDefault.completed
#print axioms JsProof.Test262.TypedSpeciesDefault.performed
#print axioms JsProof.Test262.TypedSpeciesDefault.ran
#print axioms JsProof.Test262.TypedSpeciesDefault.sound
#print axioms JsProof.Test262.TypedSpeciesDefault.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem own : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2,4,6]));var calls=0;var result;Object.defineProperty(sample,\"constructor\",{get:function(){calls++;}});result=sample.filter(function(){return true;});assert.sameValue(calls,1);assert.sameValue(Object.getPrototypeOf(result),Object.getPrototypeOf(sample));assert.sameValue(result.constructor,TA);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDefault.own

theorem species : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var calls=0;sample.constructor={};Object.defineProperty(sample.constructor,Symbol.species,{get:function(){calls++;}});sample.map(function(){});assert.sameValue(calls,1);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDefault.species

theorem nullish : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([8n,1n]));var result;sample.constructor={};result=sample.subarray(0);assert.sameValue(Object.getPrototypeOf(result),Object.getPrototypeOf(sample));assert.sameValue(result.constructor,TA);sample.constructor[Symbol.species]=null;result=sample.slice();assert.sameValue(Object.getPrototypeOf(result),Object.getPrototypeOf(sample));assert.sameValue(result.constructor,TA);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDefault.nullish

theorem bigCase : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var calls=0;sample.constructor={};Object.defineProperty(sample.constructor,Symbol.species,{get:function(){calls++;}});sample.map(function(){return 7n;});assert.sameValue(calls,1);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDefault.bigCase

theorem wrongKind : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var calls=0;sample.constructor={};Object.defineProperty(sample.constructor,Symbol.species,{get:function(){calls++;}});sample.map(function(){return 7;});assert.sameValue(calls,1);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDefault.wrongKind

theorem counter : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));var calls=0;sample.constructor={};Object.defineProperty(sample.constructor,Symbol.species,{get:function(){calls++;}});sample.map(function(){});assert.sameValue(calls,0);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDefault.counter

theorem badMissing : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([8n,1n]));var result;sample.constructor={};result=sample.subarray(0);assert.sameValue(Object.getPrototypeOf(result),Object.getPrototypeOf(sample));assert.sameValue(result.constructor,TA);sample.constructor[Symbol.species]=false;result=sample.slice();assert.sameValue(Object.getPrototypeOf(result),Object.getPrototypeOf(sample));assert.sameValue(result.constructor,TA);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDefault.badMissing

theorem notDefault : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2,4,6]));var calls=0;var result;Object.defineProperty(sample,\"constructor\",{get:function(){calls++;}});result=sample.filter(function(){return true;});assert.sameValue(calls,1);assert.sameValue(Object.getPrototypeOf(result),Object.getPrototypeOf(sample));assert.sameValue(result.constructor,undefined);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDefault.notDefault

theorem wrongSite : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2,4,6]));var calls=0;var result;Object.defineProperty(TA.prototype,\"constructor\",{get:function(){calls++;}});result=sample.filter(function(){return true;});assert.sameValue(calls,1);assert.sameValue(Object.getPrototypeOf(result),Object.getPrototypeOf(sample));assert.sameValue(result.constructor,TA);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDefault.wrongSite

theorem lineBreak : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2,4,6]));var calls=0;var result;Object.defineProperty(sample,\"constructor\",{get:function(){calls\n++;}});result=sample.filter(function(){return true;});assert.sameValue(calls,1);assert.sameValue(Object.getPrototypeOf(result),Object.getPrototypeOf(sample));assert.sameValue(result.constructor,TA);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesDefault.lineBreak
end JsProof.Test262.TypedSpeciesDefault
