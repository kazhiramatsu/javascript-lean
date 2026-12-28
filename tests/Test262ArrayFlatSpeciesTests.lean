import Test262ArrayFlatSpecies
import Test262Reflexivity

/-!
Independent getter, constructor, state, descriptor and error controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open Compound.ArithmeticNumber (sum product)
open ArrayFlat (Term Reply Reads)
open ArrayFlat.Read (atom)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment increased)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayFlatSpecies.lexAll
#print axioms JsProof.Test262.ArrayFlatSpecies.parse
#print axioms JsProof.Test262.ArrayFlatSpecies.verify
#print axioms JsProof.Test262.ArrayFlatSpecies.method
#print axioms JsProof.Test262.ArrayFlatSpecies.layout
#print axioms JsProof.Test262.ArrayFlatSpecies.access
#print axioms JsProof.Test262.ArrayFlatSpecies.invoked
#print axioms JsProof.Test262.ArrayFlatSpecies.constructed
#print axioms JsProof.Test262.ArrayFlatSpecies.tracked
#print axioms JsProof.Test262.ArrayFlatSpecies.ran
#print axioms JsProof.Test262.ArrayFlatSpecies.creates
#print axioms JsProof.Test262.ArrayFlatSpecies.null_difference
#print axioms JsProof.Test262.ArrayFlatSpecies.delegates
#print axioms JsProof.Test262.ArrayFlatSpecies.correct
#print axioms JsProof.Test262.ArrayFlatSpecies.inspected
#print axioms JsProof.Test262.ArrayFlatSpecies.instance_ok
#print axioms JsProof.Test262.ArrayFlatSpecies.custom_checked
#print axioms JsProof.Test262.ArrayFlatSpecies.cycled
#print axioms JsProof.Test262.ArrayFlatSpecies.reset_ok
#print axioms JsProof.Test262.ArrayFlatSpecies.resets_ok
#print axioms JsProof.Test262.ArrayFlatSpecies.getter_ok
#print axioms JsProof.Test262.ArrayFlatSpecies.sequence_ok
#print axioms JsProof.Test262.ArrayFlatSpecies.getters_ok
#print axioms JsProof.Test262.ArrayFlatSpecies.custom_ok
#print axioms JsProof.Test262.ArrayFlatSpecies.sound
#print axioms JsProof.Test262.ArrayFlatSpecies.passBoth

def sample (s : String) (helper : Flavor) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem null_constructor : sample "assert.sameValue(typeof Array.prototype.flatMap,'function');var a=[];var mapperFn=function(){}; a.constructor=null;assert.throws(TypeError,function(){a.flatMap(mapperFn);});a=[];a.constructor=undefined;var actual=a.flatMap(mapperFn); assert.compareArray(actual,[]);assert.sameValue(Object.getPrototypeOf(actual),Array.prototype);assert.notSameValue(actual,a);" .compare = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatSpecies.null_constructor

theorem fallback : sample "assert.sameValue(typeof Array.prototype.flatMap,'function'); var arr=[[7]]; var mapperFn=function(e){ return e; };arr.constructor={};var actual=arr.flatMap(mapperFn); assert.compareArray(actual,[7]);assert.sameValue(Object.getPrototypeOf(actual),Array.prototype);var called=2;arr.constructor={get [Symbol.species](){called++;return null;}};actual=arr.flatMap(mapperFn); assert.compareArray(actual,[7]);assert.sameValue(Object.getPrototypeOf(actual),Array.prototype);assert.sameValue(called,3);" .compare = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatSpecies.fallback

theorem getter_count : sample "assert.sameValue(typeof Array.prototype.flatMap,'function'); var arr=[[7]]; var mapperFn=function(e){ return e; };arr.constructor={};var actual=arr.flatMap(mapperFn); assert.compareArray(actual,[7]);assert.sameValue(Object.getPrototypeOf(actual),Array.prototype);var called=2;arr.constructor={get [Symbol.species](){called++;return null;}};actual=arr.flatMap(mapperFn); assert.compareArray(actual,[7]);assert.sameValue(Object.getPrototypeOf(actual),Array.prototype);assert.sameValue(called,2);" .compare = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatSpecies.getter_count

theorem descriptors : sample "assert.sameValue(typeof Array.prototype.flatMap,'function'); var arr=[[7]]; var mapperFn=function(e){ return e; };var called=3;var ctorCalled=8;function ctor(len){assert.sameValue(new.target,ctor);assert.sameValue(len,0);ctorCalled++;}arr.constructor={get [Symbol.species](){called++;return ctor;}};var actual=arr.flatMap(mapperFn);assert(actual instanceof ctor);assert.sameValue(called,4);assert.sameValue(ctorCalled,9);assert.sameValue(Object.prototype.hasOwnProperty.call(actual,'length'),false);verifyProperty(actual,'0',{configurable:true,writable:true,enumerable:true,value:7});" .properties = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatSpecies.descriptors

theorem length_absent : sample "assert.sameValue(typeof Array.prototype.flatMap,'function'); var arr=[[7]]; var mapperFn=function(e){ return e; };var called=3;var ctorCalled=8;function ctor(len){assert.sameValue(new.target,ctor);assert.sameValue(len,0);ctorCalled++;}arr.constructor={get [Symbol.species](){called++;return ctor;}};var actual=arr.flatMap(mapperFn);assert(actual instanceof ctor);assert.sameValue(called,4);assert.sameValue(ctorCalled,9);assert.sameValue(Object.prototype.hasOwnProperty.call(actual,'length'),true);verifyProperty(actual,'0',{configurable:true,writable:true,enumerable:true,value:7});" .properties = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatSpecies.length_absent

theorem ctor_error : sample "assert.sameValue(typeof Array.prototype.flatMap,'function'); var arr=[[7]]; var mapperFn=function(e){ return e; };var called=3;var ctorCalled=8;function ctor(len){assert.sameValue(new.target,ctor);assert.sameValue(len,0);ctorCalled++;throw new Test262Error();}arr.constructor={get [Symbol.species](){called++;return ctor;}};assert.throws(Test262Error,function(){arr.flatMap(mapperFn);});assert.sameValue(called,4);assert.sameValue(ctorCalled,9);" .bare = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatSpecies.ctor_error

theorem ctor_input : sample "assert.sameValue(typeof Array.prototype.flatMap,'function'); var arr=[[7]]; var mapperFn=function(e){ return e; };var called=3;var ctorCalled=8;function ctor(len){assert.sameValue(new.target,ctor);assert.sameValue(len,1);ctorCalled++;throw new Test262Error();}arr.constructor={get [Symbol.species](){called++;return ctor;}};assert.throws(Test262Error,function(){arr.flatMap(mapperFn);});assert.sameValue(called,4);assert.sameValue(ctorCalled,9);" .bare = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatSpecies.ctor_input

theorem ctor_count : sample "assert.sameValue(typeof Array.prototype.flatMap,'function'); var arr=[[7]]; var mapperFn=function(e){ return e; };var called=3;var ctorCalled=8;function ctor(len){assert.sameValue(new.target,ctor);assert.sameValue(len,0);ctorCalled++;throw new Test262Error();}arr.constructor={get [Symbol.species](){called++;return ctor;}};assert.throws(Test262Error,function(){arr.flatMap(mapperFn);});assert.sameValue(called,4);assert.sameValue(ctorCalled,8);" .bare = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatSpecies.ctor_count

#print axioms JsProof.Objects.ArrayFlat.created_first

#print axioms JsProof.Objects.ArrayFlat.at_allocation
end JsProof.Test262.ArrayFlatSpecies
