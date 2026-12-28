import Test262TypedSpeciesRegionArgs
import Test262Reflexivity

/-!
Observed arguments, forwarded formals and the resizable factory boundary.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesRegionArgs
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
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSpeciesRegionArgs.lexAll
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.parse
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.verify
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.sliced_length
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.arguments
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.region_of_length
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.requested
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.installed
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.instance_of
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.standard
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.forwarded
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.created
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.ordinary
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.fixed
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.padded
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.exclusive
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.stop_at_first
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.sound
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem one : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5]));var expectedOffset=TA.BYTES_PER_ELEMENT;var result,ctorThis;sample.constructor={};sample.constructor[Symbol.species]=function(buffer,offset,length){result=arguments;ctorThis=this;return new TA(buffer,offset,length);};sample.subarray(1);var expectArgs=sample.buffer.resizable?[sample.buffer,expectedOffset]:[sample.buffer,expectedOffset,0];assert.compareArray(result,expectArgs);assert(ctorThis instanceof sample.constructor[Symbol.species]);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.one

theorem many : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1n,0n,8n,3n]));var expectedOffset=TA.BYTES_PER_ELEMENT;var result,ctorThis;sample.constructor={};sample.constructor[Symbol.species]=function(buffer,offset,length){result=arguments;ctorThis=this;return new TA(buffer,offset,length);};sample.subarray(1);var expectArgs=sample.buffer.resizable?[sample.buffer,expectedOffset]:[sample.buffer,expectedOffset,3];assert.compareArray(result,expectArgs,\"observed\");assert(ctorThis instanceof sample.constructor[Symbol.species]);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.many

theorem changedExpected : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1n,0n,8n,3n]));var expectedOffset=TA.BYTES_PER_ELEMENT;var result,ctorThis;sample.constructor={};sample.constructor[Symbol.species]=function(buffer,offset,length){result=arguments;ctorThis=this;return new TA(buffer,offset,length);};sample.subarray(1);var expectArgs=sample.buffer.resizable?[sample.buffer,expectedOffset]:[sample.buffer,expectedOffset,2];assert.compareArray(result,expectArgs,\"observed\");assert(ctorThis instanceof sample.constructor[Symbol.species]);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.changedExpected

theorem zero : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([]));var expectedOffset=TA.BYTES_PER_ELEMENT;var result,ctorThis;sample.constructor={};sample.constructor[Symbol.species]=function(buffer,offset,length){result=arguments;ctorThis=this;return new TA(buffer,offset,length);};sample.subarray(1);var expectArgs=sample.buffer.resizable?[sample.buffer,expectedOffset]:[sample.buffer,expectedOffset,0];assert.compareArray(result,expectArgs);assert(ctorThis instanceof sample.constructor[Symbol.species]);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.zero

theorem explicitEnd : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5]));var expectedOffset=TA.BYTES_PER_ELEMENT;var result,ctorThis;sample.constructor={};sample.constructor[Symbol.species]=function(buffer,offset,length){result=arguments;ctorThis=this;return new TA(buffer,offset,length);};sample.subarray(1,undefined);var expectArgs=sample.buffer.resizable?[sample.buffer,expectedOffset]:[sample.buffer,expectedOffset,0];assert.compareArray(result,expectArgs);assert(ctorThis instanceof sample.constructor[Symbol.species]);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.explicitEnd

theorem dropped : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5]));var expectedOffset=TA.BYTES_PER_ELEMENT;var result,ctorThis;sample.constructor={};sample.constructor[Symbol.species]=function(buffer,offset,length){result=[buffer,offset];ctorThis=this;return new TA(buffer,offset,length);};sample.subarray(1);var expectArgs=sample.buffer.resizable?[sample.buffer,expectedOffset]:[sample.buffer,expectedOffset,0];assert.compareArray(result,expectArgs);assert(ctorThis instanceof sample.constructor[Symbol.species]);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.dropped

theorem noRead : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5]));var expectedOffset=TA.BYTES_PER_ELEMENT;var result,ctorThis;sample.constructor={};sample.constructor[Symbol.species]=function(buffer,offset,length){result=arguments;ctorThis=null;return new TA(buffer,offset,length);};sample.subarray(1);var expectArgs=sample.buffer.resizable?[sample.buffer,expectedOffset]:[sample.buffer,expectedOffset,0];assert.compareArray(result,expectArgs);assert(ctorThis instanceof sample.constructor[Symbol.species]);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.noRead

theorem noBoundary : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5]));var expectedOffset=TA.BYTES_PER_ELEMENT;var result,ctorThis;sample.constructor={};sample.constructor[Symbol.species]=function(buffer,offset,length){result=arguments;ctorThis=this;return\nnew TA(buffer,offset,length);};sample.subarray(1);var expectArgs=sample.buffer.resizable?[sample.buffer,expectedOffset]:[sample.buffer,expectedOffset,0];assert.compareArray(result,expectArgs);assert(ctorThis instanceof sample.constructor[Symbol.species]);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesRegionArgs.noBoundary
end JsProof.Test262.TypedSpeciesRegionArgs
