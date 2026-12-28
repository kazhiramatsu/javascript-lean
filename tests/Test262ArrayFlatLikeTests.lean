import Test262ArrayFlatLike
import Test262Reflexivity

/-!
Independent large gaps, poisoned length, inherited conversion and rejected controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatLike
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

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayFlatLike.lexAll
#print axioms JsProof.Test262.ArrayFlatLike.parse
#print axioms JsProof.Test262.ArrayFlatLike.verify
#print axioms JsProof.Test262.ArrayFlatLike.entered
#print axioms JsProof.Test262.ArrayFlatLike.observed
#print axioms JsProof.Test262.ArrayFlatLike.conversion_checked
#print axioms JsProof.Test262.ArrayFlatLike.fallback
#print axioms JsProof.Test262.ArrayFlatLike.rejected
#print axioms JsProof.Test262.ArrayFlatLike.first_get
#print axioms JsProof.Test262.ArrayFlatLike.repeated_get
#print axioms JsProof.Test262.ArrayFlatLike.mapped_pair
#print axioms JsProof.Test262.ArrayFlatLike.ordinary
#print axioms JsProof.Test262.ArrayFlatLike.completed
#print axioms JsProof.Test262.ArrayFlatLike.each
#print axioms JsProof.Test262.ArrayFlatLike.sound
#print axioms JsProof.Test262.ArrayFlatLike.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem long_gap : sample "function fn(e){return [8,e*3];}var a;var actual;a={length:1000000001,[1000000000]:7,};actual=[].flatMap.call(a,fn);assert.compareArray(actual,[8,21]);assert.sameValue(Object.getPrototypeOf(actual),Array.prototype);" true = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatLike.long_gap

theorem one_fetch : sample "function fn(e){return [8,e*3];}var a;var actual;var called=false;a={get length(){if(!called){called=true;return 2;}else{throw 'again';}},1:7,get 2(){throw 'boundary';},};actual=[].flatMap.call(a,fn);assert.compareArray(actual,[8,21]);assert.sameValue(Object.getPrototypeOf(actual),Array.prototype);" true = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatLike.one_fetch

theorem visible_poison : sample "function fn(e){return [8,e*3];}var a;var actual;var called=false;a={get length(){if(!called){called=true;return 3;}else{throw 'again';}},1:7,get 2(){throw 'boundary';},};actual=[].flatMap.call(a,fn);assert.compareArray(actual,[8,21]);assert.sameValue(Object.getPrototypeOf(actual),Array.prototype);" true = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatLike.visible_poison

theorem inserted : sample "function fn(e){return [8,e*3];}var a;var actual;a={length:1000000001,5:1,[1000000000]:7,};actual=[].flatMap.call(a,fn);assert.compareArray(actual,[8,21]);assert.sameValue(Object.getPrototypeOf(actual),Array.prototype);" true = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatLike.inserted

theorem symbol_length : sample "assert.sameValue(typeof Array.prototype.flatMap,'function');function fn(e){return e;}var arr={length:Symbol()};assert.throws(TypeError,function(){[].flatMap.call(arr,fn);});" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatLike.symbol_length

theorem fallback_get : sample "assert.sameValue(typeof Array.prototype.flatMap,'function');function fn(e){return e;}var arr={length:Symbol()};assert.throws(TypeError,function(){[].flatMap.call(arr,fn);});arr={length:{toString(){throw new Test262Error()}}};assert.throws(Test262Error,function(){[].flatMap.call(arr,fn);});" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatLike.fallback_get

theorem hint : sample "assert.sameValue(typeof Array.prototype.flatMap,'function');function fn(e){return e;}var arr={length:Symbol()};assert.throws(TypeError,function(){[].flatMap.call(arr,fn);});arr={length:{[Symbol.toPrimitive](){throw new Test262Error()}}};assert.throws(Test262Error,function(){[].flatMap.call(arr,fn);});" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatLike.hint

theorem faults : sample "assert.sameValue(typeof Array.prototype.flatMap,'function');function fn(e){return e;}var arr={length:Symbol()};assert.throws(TypeError,function(){[].flatMap.call(arr,fn);});arr={get length(){throw new Test262Error()}};assert.throws(Test262Error,function(){[].flatMap.call(arr,fn);});arr={length:{valueOf(){throw new Test262Error()}}};assert.throws(Test262Error,function(){[].flatMap.call(arr,fn);});" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatLike.faults

theorem wrong_kind : sample "assert.sameValue(typeof Array.prototype.flatMap,'function');function fn(e){return e;}var arr={length:Symbol()};assert.throws(Test262Error,function(){[].flatMap.call(arr,fn);});" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatLike.wrong_kind

#print axioms JsProof.Objects.ArrayFlat.Gap.absent
#print axioms JsProof.Objects.ArrayFlat.Gap.succ_width
#print axioms JsProof.Objects.ArrayFlat.Gap.bridge
#print axioms JsProof.Objects.ArrayFlat.Gap.restore
#print axioms JsProof.Objects.ArrayFlat.Gap.through
#print axioms JsProof.Objects.ArrayFlat.Gap.path_sound
#print axioms JsProof.Objects.ArrayFlat.Gap.finish_sound
#print axioms JsProof.Objects.ArrayFlat.Gap.sound
#print axioms JsProof.Objects.ArrayFlat.Gap.independent
end JsProof.Test262.ArrayFlatLike
