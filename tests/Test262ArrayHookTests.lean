import Test262ArrayHook
import Test262Reflexivity

/-!
Independent mutable getter and setter controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHook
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

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

open ArrayBorrow (slot name)
open ArrayOrder.Read (post)
open Properties (Fields)
open IteratorMutate (increment increased)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayHook.lexAll
#print axioms JsProof.Test262.ArrayHook.parse
#print axioms JsProof.Test262.ArrayHook.verify
#print axioms JsProof.Test262.ArrayHook.start
#print axioms JsProof.Test262.ArrayHook.hole
#print axioms JsProof.Test262.ArrayHook.read
#print axioms JsProof.Test262.ArrayHook.installed
#print axioms JsProof.Test262.ArrayHook.protected_by
#print axioms JsProof.Test262.ArrayHook.frozen
#print axioms JsProof.Test262.ArrayHook.body
#print axioms JsProof.Test262.ArrayHook.invoked
#print axioms JsProof.Test262.ArrayHook.saw_getter
#print axioms JsProof.Test262.ArrayHook.saw_setter
#print axioms JsProof.Test262.ArrayHook.refused
#print axioms JsProof.Test262.ArrayHook.measured
#print axioms JsProof.Test262.ArrayHook.removing
#print axioms JsProof.Test262.ArrayHook.inserting
#print axioms JsProof.Test262.ArrayHook.erased
#print axioms JsProof.Test262.ArrayHook.triggered
#print axioms JsProof.Test262.ArrayHook.ran
#print axioms JsProof.Test262.ArrayHook.replayed
#print axioms JsProof.Test262.ArrayHook.zero
#print axioms JsProof.Test262.ArrayHook.zero_key
#print axioms JsProof.Test262.ArrayHook.missing
#print axioms JsProof.Test262.ArrayHook.observed
#print axioms JsProof.Test262.ArrayHook.sound
#print axioms JsProof.Test262.ArrayHook.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem read_freeze : sample "var array = new Array(1);var hits=2;Object.defineProperty(Array.prototype,'0',{get(){ Object.freeze(array);hits++; }});assert.throws(TypeError,function(){ array.shift(); });assert(!array.hasOwnProperty(0));assert.sameValue(array.length,1);assert.sameValue(hits,3);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHook.read_freeze

theorem set_lock : sample "var array = [];var hits=3;Object.defineProperty(Array.prototype,'0',{set(_val){ Object.defineProperty(array,\"length\",{writable:false});hits++; },});assert.throws(TypeError,function(){array.unshift(22);});assert(!array.hasOwnProperty(0));assert.sameValue(array.length,0);assert.sameValue(hits,4);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHook.set_lock

theorem wrong_after : sample "var array = new Array(1);var hits=2;Object.defineProperty(Array.prototype,'0',{get(){ Object.freeze(array);hits++; }});assert.throws(TypeError,function(){ array.shift(); });assert(!array.hasOwnProperty(0));assert.sameValue(array.length,1);assert.sameValue(hits,2);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHook.wrong_after

theorem wrong_hook : sample "var array = [];var hits=3;Object.defineProperty(Array.prototype,'0',{get(){ Object.defineProperty(array,\"length\",{writable:false});hits++; },});assert.throws(TypeError,function(){array.unshift(22);});assert(!array.hasOwnProperty(0));assert.sameValue(array.length,0);assert.sameValue(hits,4);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHook.wrong_hook

theorem wrong_property : sample "var array = [];var hits=3;Object.defineProperty(Array.prototype,'1',{set(_val){ Object.defineProperty(array,\"length\",{writable:false});hits++; },});assert.throws(TypeError,function(){array.unshift(22);});assert(!array.hasOwnProperty(0));assert.sameValue(array.length,0);assert.sameValue(hits,4);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHook.wrong_property

theorem wrong_length : sample "var array = new Array(1);var hits=2;Object.defineProperty(Array.prototype,'0',{get(){ Object.freeze(array);hits++; }});assert.throws(TypeError,function(){ array.shift(); });assert(!array.hasOwnProperty(0));assert.sameValue(array.length,0);assert.sameValue(hits,3);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHook.wrong_length

theorem broken_post : sample "var array = [];var hits=3;Object.defineProperty(Array.prototype,'0',{set(_val){ Object.defineProperty(array,\"length\",{writable:false});hits\n++; },});assert.throws(TypeError,function(){array.unshift(22);});assert(!array.hasOwnProperty(0));assert.sameValue(array.length,0);assert.sameValue(hits,4);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHook.broken_post

#print axioms JsProof.Objects.ArrayEnds.Locked.script_remove
#print axioms JsProof.Objects.ArrayEnds.Locked.script_insert
#print axioms JsProof.Objects.ArrayEnds.Locked.blocked

#print axioms JsProof.Objects.ArrayEnds.Locked.preserved
end JsProof.Test262.ArrayHook
