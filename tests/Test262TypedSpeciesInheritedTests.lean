import Test262TypedSpeciesInherited
import Test262Reflexivity

/-!
Default selection, getter effects and codec validation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesInherited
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

#print axioms JsProof.Test262.TypedSpeciesInherited.lexAll
#print axioms JsProof.Test262.TypedSpeciesInherited.parse
#print axioms JsProof.Test262.TypedSpeciesInherited.verify
#print axioms JsProof.Test262.TypedSpeciesInherited.sound
#print axioms JsProof.Test262.TypedSpeciesInherited.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem retained : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2,4,6]));var calls=0;var result;Object.defineProperty(TA.prototype,\"constructor\",{get:function(){calls++;}});result=sample.filter(function(){return true;});assert.sameValue(calls,1);assert.sameValue(Object.getPrototypeOf(result),Object.getPrototypeOf(sample));assert.sameValue(result.constructor,undefined);calls=9;result.constructor;assert.sameValue(calls,10);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesInherited.retained

theorem noIncrement : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2,4,6]));var calls=0;var result;Object.defineProperty(TA.prototype,\"constructor\",{get:function(){calls++;}});result=sample.filter(function(){return true;});assert.sameValue(calls,1);assert.sameValue(Object.getPrototypeOf(result),Object.getPrototypeOf(sample));assert.sameValue(result.constructor,undefined);calls=9;result.constructor;assert.sameValue(calls,9);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesInherited.noIncrement

theorem wrongFactory : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2,4,6]));var calls=0;var result;Object.defineProperty(TA.prototype,\"constructor\",{get:function(){calls++;}});result=sample.filter(function(){return true;});assert.sameValue(calls,1);assert.sameValue(Object.getPrototypeOf(result),Object.getPrototypeOf(sample));assert.sameValue(result.constructor,undefined);calls=9;result.constructor;assert.sameValue(calls,10);},null,[\"arraylike\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesInherited.wrongFactory

theorem badResult : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2,4,6]));var calls=0;var result;Object.defineProperty(TA.prototype,\"constructor\",{get:function(){calls++;}});result=sample.filter(function(){return true;});assert.sameValue(calls,1);assert.sameValue(Object.getPrototypeOf(result),Object.getPrototypeOf(sample));assert.sameValue(result.constructor,TA);calls=9;result.constructor;assert.sameValue(calls,10);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesInherited.badResult
end JsProof.Test262.TypedSpeciesInherited
