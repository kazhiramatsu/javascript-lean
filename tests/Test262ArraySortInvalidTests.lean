import Test262ArraySortInvalid
import Test262Reflexivity

/-!
Independent direct and loop controls, accessor and token boundaries.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortInvalid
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
open ArrayEdge.Read (throwing)
open ArraySort (Method Executes)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.ArraySort.Gate.before_receiver
#print axioms JsProof.Objects.ArraySort.Gate.independent
#print axioms JsProof.Objects.ArraySort.Gate.same_failure
#print axioms JsProof.Test262.ArraySortInvalid.lexAll
#print axioms JsProof.Test262.ArraySortInvalid.parse
#print axioms JsProof.Test262.ArraySortInvalid.verify
#print axioms JsProof.Test262.ArraySortInvalid.classifications
#print axioms JsProof.Test262.ArraySortInvalid.getter_throws
#print axioms JsProof.Test262.ArraySortInvalid.if_undefined
#print axioms JsProof.Test262.ArraySortInvalid.rejects
#print axioms JsProof.Test262.ArraySortInvalid.not_a_function
#print axioms JsProof.Test262.ArraySortInvalid.scalar
#print axioms JsProof.Test262.ArraySortInvalid.described
#print axioms JsProof.Test262.ArraySortInvalid.symbol_without_new
#print axioms JsProof.Test262.ArraySortInvalid.number_roundtrip
#print axioms JsProof.Test262.ArraySortInvalid.links
#print axioms JsProof.Test262.ArraySortInvalid.failure
#print axioms JsProof.Test262.ArraySortInvalid.checked_fixed
#print axioms JsProof.Test262.ArraySortInvalid.negated
#print axioms JsProof.Test262.ArraySortInvalid.checked_loop
#print axioms JsProof.Test262.ArraySortInvalid.assertions
#print axioms JsProof.Test262.ArraySortInvalid.every_attempt
#print axioms JsProof.Test262.ArraySortInvalid.every_pair
#print axioms JsProof.Test262.ArraySortInvalid.sound
#print axioms JsProof.Test262.ArraySortInvalid.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem listClaims : sample "var sample=[8];var poisoned={get length(){throw new Test262Error('hook');}};assert.throws(TypeError,function(){sample.sort('word');},'string');assert.throws(TypeError,function(){[].sort.call(poisoned,/a/g);},'pattern');assert.throws(TypeError,function(){sample.sort(null);},'empty');" = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySortInvalid.listClaims

theorem forClaims : sample "var getLengthThrow={get length(){throw new Test262Error('hook');}};var invalidComparators=[Symbol(),2n,/a/g,{},[],false,7];for(var i=0;i<invalidComparators.length;i++){assert.throws(TypeError,function(){[8].toSorted(invalidComparators[i]);},String(invalidComparators[i])+' receiver');assert.throws(TypeError,function(){Array.prototype.toSorted.call(getLengthThrow,invalidComparators[i]);},String(invalidComparators[i])+' blocker');}" = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySortInvalid.forClaims

theorem undefinedComparator : sample "var sample=[8];var poisoned={get length(){throw new Test262Error('hook');}};assert.throws(TypeError,function(){sample.sort('word');},'string');assert.throws(TypeError,function(){[].sort.call(poisoned,/a/g);},'pattern');assert.throws(TypeError,function(){sample.sort(undefined);},'empty');" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortInvalid.undefinedComparator

theorem undefinedItem : sample "var getLengthThrow={get length(){throw new Test262Error('hook');}};var invalidComparators=[Symbol(),2n,/a/g,{},[],undefined,7];for(var i=0;i<invalidComparators.length;i++){assert.throws(TypeError,function(){[8].toSorted(invalidComparators[i]);},String(invalidComparators[i])+' receiver');assert.throws(TypeError,function(){Array.prototype.toSorted.call(getLengthThrow,invalidComparators[i]);},String(invalidComparators[i])+' blocker');}" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortInvalid.undefinedItem

theorem argumentGap : sample "var getLengthThrow={get length(){throw new Test262Error('hook');}};var invalidComparators=[Symbol(),2n,/a/ g,{},[],false,7];for(var i=0;i<invalidComparators.length;i++){assert.throws(TypeError,function(){[8].toSorted(invalidComparators[i]);},String(invalidComparators[i])+' receiver');assert.throws(TypeError,function(){Array.prototype.toSorted.call(getLengthThrow,invalidComparators[i]);},String(invalidComparators[i])+' blocker');}" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortInvalid.argumentGap

theorem otherPattern : sample "var sample=[8];var poisoned={get length(){throw new Test262Error('hook');}};assert.throws(TypeError,function(){sample.sort('word');},'string');assert.throws(TypeError,function(){[].sort.call(poisoned,/a /g);},'pattern');assert.throws(TypeError,function(){sample.sort(null);},'empty');" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortInvalid.otherPattern

theorem badIndex : sample "var getLengthThrow={get length(){throw new Test262Error('hook');}};var invalidComparators=[Symbol(),2n,/a/g,{},[],false,7];for(var i=0;i<invalidComparators.length;i++){assert.throws(TypeError,function(){[8].toSorted(invalidComparators[0]);},String(invalidComparators[i])+' receiver');assert.throws(TypeError,function(){Array.prototype.toSorted.call(getLengthThrow,invalidComparators[i]);},String(invalidComparators[i])+' blocker');}" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortInvalid.badIndex

theorem badCall : sample "var sample=[8];var poisoned={get length(){throw new Test262Error('hook');}};assert.throws(Test262Error,function(){sample.sort('word');},'string');assert.throws(TypeError,function(){[].sort.call(poisoned,/a/g);},'pattern');assert.throws(TypeError,function(){sample.sort(null);},'empty');" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortInvalid.badCall

theorem badLength : sample "var getLengthThrow={get length(){throw\nnew Test262Error('hook');}};var invalidComparators=[Symbol(),2n,/a/g,{},[],false,7];for(var i=0;i<invalidComparators.length;i++){assert.throws(TypeError,function(){[8].toSorted(invalidComparators[i]);},String(invalidComparators[i])+' receiver');assert.throws(TypeError,function(){Array.prototype.toSorted.call(getLengthThrow,invalidComparators[i]);},String(invalidComparators[i])+' blocker');}" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortInvalid.badLength

theorem badTail : sample "var sample=[8];var poisoned={get length(){throw new Test262Error('hook');}};assert.throws(TypeError,function(){sample.sort('word');},'string');assert.throws(TypeError,function(){[].sort.call(poisoned,/a/g);},'pattern');assert.throws(TypeError,function(){sample.sort(null);},'empty');poisoned.length;" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortInvalid.badTail
end JsProof.Test262.ArraySortInvalid
