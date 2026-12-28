import Test262ArrayFlatTyped
import Test262Reflexivity

/-!
Independent byte image, typed receiver, identity and abrupt getter controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatTyped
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
open ArrayFlat (Term Reads Reply)
open ArrayFlatSpecies.Read (arrayTerm)
open ArrayAt.Read (series)
open IteratorBuild.Read (equal)
open IteratorMutate (increment)

open ArrayFlatLike (enter entered Entered request engine mapped observe observed Observed)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayFlatTyped.lexAll
#print axioms JsProof.Test262.ArrayFlatTyped.parse
#print axioms JsProof.Test262.ArrayFlatTyped.verify
#print axioms JsProof.Test262.ArrayFlatTyped.zero_cell
#print axioms JsProof.Test262.ArrayFlatTyped.zero_mirror
#print axioms JsProof.Test262.ArrayFlatTyped.physical
#print axioms JsProof.Test262.ArrayFlatTyped.cells_literal
#print axioms JsProof.Test262.ArrayFlatTyped.literal_image
#print axioms JsProof.Test262.ArrayFlatTyped.layout
#print axioms JsProof.Test262.ArrayFlatTyped.allocated
#print axioms JsProof.Test262.ArrayFlatTyped.poisoned
#print axioms JsProof.Test262.ArrayFlatTyped.poison_installed
#print axioms JsProof.Test262.ArrayFlatTyped.read_matches
#print axioms JsProof.Test262.ArrayFlatTyped.hasIndex
#print axioms JsProof.Test262.ArrayFlatTyped.getIndex
#print axioms JsProof.Test262.ArrayFlatTyped.access
#print axioms JsProof.Test262.ArrayFlatTyped.blocked
#print axioms JsProof.Test262.ArrayFlatTyped.skipped
#print axioms JsProof.Test262.ArrayFlatTyped.completed
#print axioms JsProof.Test262.ArrayFlatTyped.setup_ok
#print axioms JsProof.Test262.ArrayFlatTyped.self_get
#print axioms JsProof.Test262.ArrayFlatTyped.denied
#print axioms JsProof.Test262.ArrayFlatTyped.original_ok
#print axioms JsProof.Test262.ArrayFlatTyped.finished
#print axioms JsProof.Test262.ArrayFlatTyped.wrapped
#print axioms JsProof.Test262.ArrayFlatTyped.complete
#print axioms JsProof.Test262.ArrayFlatTyped.sound
#print axioms JsProof.Test262.ArrayFlatTyped.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem fixed_view : sample "function same(e){return e;}var ta;var actual;ta=new Int32Array([65,8]);Object.defineProperty(ta,\"constructor\",{get(){throw \"forbidden\"}});actual=[].flatMap.call(ta,same);assert.compareArray(actual,[65,8]);assert.sameValue(Object.getPrototypeOf(actual),Array.prototype);assert.sameValue(actual instanceof Int32Array,false);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatTyped.fixed_view

theorem zeroed : sample "function same(e){return e;}var ta;var actual;ta=new Int32Array(2);Object.defineProperty(ta,\"constructor\",{get(){throw \"forbidden\"}});actual=[].flatMap.call(ta,same);assert.compareArray(actual,[0,0]);assert.sameValue(Object.getPrototypeOf(actual),Array.prototype);assert.sameValue(actual instanceof Int32Array,false);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatTyped.zeroed

theorem nested : sample "function fn(e){return e;}var obj1={length:23,0:\"\",toString(){return \"A\";}};var obj2=new Int32Array(5);var obj3={get length(){throw \"bad\"},toString(){return \"C\";}};var arr=[obj1,obj2,obj3];var actual=arr.flatMap(fn);assert.compareArray(actual,arr);assert.notSameValue(actual,arr);var arrLike={length:4,0:obj1,1:obj2,2:obj3,get 3(){return arrLike},toString(){return \"Z\";}};actual=[].flatMap.call(arrLike,fn);assert.compareArray(actual,[obj1,obj2,obj3,arrLike]);assert.notSameValue(actual,arrLike);assert.sameValue(Object.getPrototypeOf(actual),Array.prototype);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatTyped.nested

theorem wrong_type : sample "function same(e){return e;}var ta;var actual;ta=new Int32Array([65,8]);Object.defineProperty(ta,\"constructor\",{get(){throw \"forbidden\"}});actual=[].flatMap.call(ta,same);assert.compareArray(actual,[65,8]);assert.sameValue(Object.getPrototypeOf(actual),Array.prototype);assert.sameValue(actual instanceof Int32Array,true);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatTyped.wrong_type

theorem bad_image : sample "function same(e){return e;}var ta;var actual;ta=new Int32Array([65,9]);Object.defineProperty(ta,\"constructor\",{get(){throw \"forbidden\"}});actual=[].flatMap.call(ta,same);assert.compareArray(actual,[65,8]);assert.sameValue(Object.getPrototypeOf(actual),Array.prototype);assert.sameValue(actual instanceof Int32Array,false);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatTyped.bad_image

theorem wrong_self : sample "function fn(e){return e;}var obj1={length:23,0:\"\",toString(){return \"A\";}};var obj2=new Int32Array(5);var obj3={get length(){throw \"bad\"},toString(){return \"C\";}};var arr=[obj1,obj2,obj3];var actual=arr.flatMap(fn);assert.compareArray(actual,arr);assert.notSameValue(actual,arr);var arrLike={length:4,0:obj1,1:obj2,2:obj3,get 3(){return arrLike},toString(){return \"Z\";}};actual=[].flatMap.call(arrLike,fn);assert.compareArray(actual,[obj1,obj2,obj3,obj3]);assert.notSameValue(actual,arrLike);assert.sameValue(Object.getPrototypeOf(actual),Array.prototype);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatTyped.wrong_self

theorem getter_returns_nothing : sample "function fn(e){return e;}var obj1={length:23,0:\"\",toString(){return \"A\";}};var obj2=new Int32Array(5);var obj3={get length(){throw \"bad\"},toString(){return \"C\";}};var arr=[obj1,obj2,obj3];var actual=arr.flatMap(fn);assert.compareArray(actual,arr);assert.notSameValue(actual,arr);var arrLike={length:4,0:obj1,1:obj2,2:obj3,get 3(){return\narrLike},toString(){return \"Z\";}};actual=[].flatMap.call(arrLike,fn);assert.compareArray(actual,[obj1,obj2,obj3,arrLike]);assert.notSameValue(actual,arrLike);assert.sameValue(Object.getPrototypeOf(actual),Array.prototype);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatTyped.getter_returns_nothing
end JsProof.Test262.ArrayFlatTyped
