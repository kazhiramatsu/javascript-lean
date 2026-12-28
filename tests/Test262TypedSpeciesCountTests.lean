import Test262TypedSpeciesCount
import Test262Reflexivity

/-!
Minimum length, captured arguments and callback checks.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesCount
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
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSpeciesCount.lexAll
#print axioms JsProof.Test262.TypedSpeciesCount.parse
#print axioms JsProof.Test262.TypedSpeciesCount.verify
#print axioms JsProof.Test262.TypedSpeciesCount.collected
#print axioms JsProof.Test262.TypedSpeciesCount.computed
#print axioms JsProof.Test262.TypedSpeciesCount.getter
#print axioms JsProof.Test262.TypedSpeciesCount.allocated
#print axioms JsProof.Test262.TypedSpeciesCount.copied
#print axioms JsProof.Test262.TypedSpeciesCount.outside
#print axioms JsProof.Test262.TypedSpeciesCount.map_length
#print axioms JsProof.Test262.TypedSpeciesCount.applied
#print axioms JsProof.Test262.TypedSpeciesCount.captured
#print axioms JsProof.Test262.TypedSpeciesCount.ran
#print axioms JsProof.Test262.TypedSpeciesCount.executed
#print axioms JsProof.Test262.TypedSpeciesCount.sound
#print axioms JsProof.Test262.TypedSpeciesCount.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem numeric : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([6,8,5,9]));var result,ctorThis;sample.constructor={};sample.constructor[Symbol.species]=function(count){result=arguments;ctorThis=this;return new TA(count);};sample.map(function(v){return v===9;});assert.sameValue(result.length,1);assert.sameValue(result[0],4);assert(ctorThis instanceof sample.constructor[Symbol.species]);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesCount.numeric

theorem bigFilter : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1n,8n]));var result,ctorThis;sample.constructor={};sample.constructor[Symbol.species]=function(count){result=arguments;ctorThis=this;return new TA(count);};sample.filter(function(v){return v===8n;});assert.sameValue(result.length,1);assert.sameValue(result[0],1);assert(ctorThis instanceof sample.constructor[Symbol.species]);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesCount.bigFilter

theorem suffix : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([6,8,5,9]));var result,ctorThis;sample.constructor={};sample.constructor[Symbol.species]=function(count){result=arguments;ctorThis=this;return new TA(count);};sample.slice(2);assert.sameValue(result.length,1);assert.sameValue(result[0],2);assert(ctorThis instanceof sample.constructor[Symbol.species]);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesCount.suffix

theorem bigger : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(4));var customCount,result;sample.constructor={};sample.constructor[Symbol.species]=function(){return new TA(customCount);};customCount=4;result=sample.map(function(){return 1n;});assert.sameValue(result.length,customCount);customCount=7;result=sample.map(function(){return 1n;});assert.sameValue(result.length,customCount);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesCount.bigger

theorem both : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(4));var customCount,result;sample.constructor={};sample.constructor[Symbol.species]=function(){return new TA(customCount);};customCount=4;result=sample.slice();assert.sameValue(result.length,customCount);customCount=7;result=sample.slice();assert.sameValue(result.length,customCount);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesCount.both

theorem allTrue : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(4));var customCount,result;sample.constructor={};sample.constructor[Symbol.species]=function(){return new TA(customCount);};customCount=4;result=sample.filter(function(){return true;});assert.sameValue(result.length,customCount);customCount=7;result=sample.filter(function(){return true;});assert.sameValue(result.length,customCount);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesCount.allTrue

theorem arity : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([6,8,5,9]));var result,ctorThis;sample.constructor={};sample.constructor[Symbol.species]=function(count){result=arguments;ctorThis=this;return new TA(count);};sample.map(function(v){return v===9;});assert.sameValue(result.length,2);assert.sameValue(result[0],4);assert(ctorThis instanceof sample.constructor[Symbol.species]);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesCount.arity

theorem mismatch : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1n,8n]));var result,ctorThis;sample.constructor={};sample.constructor[Symbol.species]=function(count){result=arguments;ctorThis=this;return new TA(count);};sample.filter(function(v){return v===8;});assert.sameValue(result.length,1);assert.sameValue(result[0],1);assert(ctorThis instanceof sample.constructor[Symbol.species]);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesCount.mismatch

theorem wrongCount : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([6,8,5,9]));var result,ctorThis;sample.constructor={};sample.constructor[Symbol.species]=function(count){result=arguments;ctorThis=this;return new TA(count);};sample.slice(1);assert.sameValue(result.length,1);assert.sameValue(result[0],2);assert(ctorThis instanceof sample.constructor[Symbol.species]);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesCount.wrongCount

theorem shorter : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(4));var customCount,result;sample.constructor={};sample.constructor[Symbol.species]=function(){return new TA(customCount);};customCount=4;result=sample.map(function(){return 1n;});assert.sameValue(result.length,customCount);customCount=3;result=sample.map(function(){return 1n;});assert.sameValue(result.length,customCount);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesCount.shorter

theorem breaks : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([6,8,5,9]));var result,ctorThis;sample.constructor={};sample.constructor[Symbol.species]=function(count){result=arguments;ctorThis=this;return new TA(count);};sample.map(function(v){return\nv===9;});assert.sameValue(result.length,1);assert.sameValue(result[0],4);assert(ctorThis instanceof sample.constructor[Symbol.species]);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesCount.breaks

theorem body : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(4));var customCount,result;sample.constructor={};sample.constructor[Symbol.species]=function(){return new TA(1);};customCount=4;result=sample.slice();assert.sameValue(result.length,customCount);customCount=7;result=sample.slice();assert.sameValue(result.length,customCount);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesCount.body
end JsProof.Test262.TypedSpeciesCount
