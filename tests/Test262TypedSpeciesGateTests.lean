import Test262TypedSpeciesGate
import Test262Reflexivity

/-!
Species errors, callback order, constructor validity and short results.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSpeciesGate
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
open TypedSpecies (Input Memory Edit Site Op Failure Changed Began Complete)
open TypedSpecies.Read (ctor box species define input literal assertion write endAll)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSpeciesGate.lexAll
#print axioms JsProof.Test262.TypedSpeciesGate.parse
#print axioms JsProof.Test262.TypedSpeciesGate.verify
#print axioms JsProof.Test262.TypedSpeciesGate.performed
#print axioms JsProof.Test262.TypedSpeciesGate.ran
#print axioms JsProof.Test262.TypedSpeciesGate.sound
#print axioms JsProof.Test262.TypedSpeciesGate.passBoth

#print axioms JsProof.Test262.TypedSpecies.ordinary
#print axioms JsProof.Test262.TypedSpecies.keys
#print axioms JsProof.Test262.TypedSpecies.dispatch
#print axioms JsProof.Test262.TypedSpecies.default
#print axioms JsProof.Test262.TypedSpecies.located
#print axioms JsProof.Test262.TypedSpecies.ordinary_key
#print axioms JsProof.Test262.TypedSpecies.applied
#print axioms JsProof.Test262.TypedSpecies.changed
#print axioms JsProof.Test262.TypedSpecies.inherited
#print axioms JsProof.Test262.TypedSpecies.small
#print axioms JsProof.Test262.TypedSpecies.found
#print axioms JsProof.Test262.TypedSpecies.lookup
#print axioms JsProof.Test262.TypedSpecies.length
#print axioms JsProof.Test262.TypedSpecies.filtered
#print axioms JsProof.Test262.TypedSpecies.began
#print axioms JsProof.Test262.TypedSpecies.short_result
#print axioms JsProof.Test262.TypedSpecies.denied
#print axioms JsProof.Test262.TypedSpecies.rejected
#print axioms JsProof.Test262.TypedSpecies.selected
#print axioms JsProof.Test262.TypedSpecies.complete
#print axioms JsProof.Objects.TypedArrays.Species.create_iff
#print axioms JsProof.Objects.TypedArrays.Species.run_iff
#print axioms JsProof.Objects.TypedArrays.Species.unique
#print axioms JsProof.Objects.TypedArrays.Species.checked
#print axioms JsProof.Objects.TypedArrays.Species.validated
#print axioms JsProof.Objects.TypedArrays.Species.produced
#print axioms JsProof.Objects.TypedArrays.Species.short
#print axioms JsProof.Objects.TypedArrays.Species.region
#print axioms JsProof.Objects.TypedArrays.Species.different

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem abrupt : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));Object.defineProperty(sample,\"constructor\",{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){sample.subarray(0);});});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesGate.abrupt

theorem secondGet : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));sample.constructor={};Object.defineProperty(sample.constructor,Symbol.species,{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){sample.map(function(){return 9n;});});});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesGate.secondGet

theorem ordinary : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));var ctor=function(){};sample.constructor={};sample.constructor[Symbol.species]=ctor;assert.throws(TypeError,function(){sample.slice();});});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesGate.ordinary

theorem mapSkipped : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));sample.constructor={};sample.constructor[Symbol.species]=Array;assert.throws(TypeError,function(){sample.map(function(){});});});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesGate.mapSkipped

theorem short : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2,3]));sample.constructor={};sample.constructor[Symbol.species]=function(){return new TA();};assert.throws(TypeError,function(){sample.filter(function(){return true;});});});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesGate.short

theorem badCtor : sample "var callbackfn=function(){return true;};testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));sample.constructor=null;assert.throws(TypeError,function(){sample.filter(callbackfn);},\"bad\");sample.constructor=Symbol(\"x\");assert.throws(TypeError,function(){sample.filter(callbackfn);});});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesGate.badCtor

theorem badSpecies : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));sample.constructor={};sample.constructor[Symbol.species]=false;assert.throws(TypeError,function(){sample.subarray(0);});sample.constructor[Symbol.species]={};assert.throws(TypeError,function(){sample.subarray(0);});});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesGate.badSpecies

theorem unbound : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));sample.constructor=null;assert.throws(TypeError,function(){sample.filter(callbackfn);},\"bad\");sample.constructor=Symbol(\"x\");assert.throws(TypeError,function(){sample.filter(callbackfn);});});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesGate.unbound

theorem wrongError : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));sample.constructor={};Object.defineProperty(sample.constructor,Symbol.species,{get:function(){throw new Test262Error();}});assert.throws(TypeError,function(){sample.map(function(){return 9n;});});});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesGate.wrongError

theorem filterEmpty : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2,3]));sample.constructor={};sample.constructor[Symbol.species]=function(){return new TA();};assert.throws(TypeError,function(){sample.filter(function(){return false;});});});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesGate.filterEmpty

theorem region : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2,3]));sample.constructor={};sample.constructor[Symbol.species]=function(){return new TA();};assert.throws(TypeError,function(){sample.subarray(0);});});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesGate.region

theorem nullAsDefault : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));sample.constructor={};sample.constructor[Symbol.species]=null;assert.throws(TypeError,function(){sample.subarray(0);});sample.constructor[Symbol.species]={};assert.throws(TypeError,function(){sample.subarray(0);});});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesGate.nullAsDefault

theorem free : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));sample.constructor={};sample.constructor[Symbol.species]=ctor;assert.throws(TypeError,function(){sample.slice();});});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesGate.free

theorem wrongGet : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));Object.defineProperty(sample,\"constructor2\",{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){sample.subarray(0);});});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesGate.wrongGet

theorem countMap : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,2]));var callCount=0;Object.defineProperty(sample,\"constructor\",{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){sample.map(function(){callCount++;});});assert.sameValue(callCount,0);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesGate.countMap

theorem wouldHaveRun : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,2]));var callCount=0;Object.defineProperty(sample,\"constructor\",{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){sample.map(function(){callCount++;});});assert.sameValue(callCount,1);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSpeciesGate.wouldHaveRun
#print axioms JsProof.Test262.TypedSpecies.empty_ignores
#print axioms JsProof.Test262.TypedSpecies.auto_subarray

end JsProof.Test262.TypedSpeciesGate
