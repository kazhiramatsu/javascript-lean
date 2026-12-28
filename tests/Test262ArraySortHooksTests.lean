import Test262ArraySortHooks
import Test262Reflexivity

/-!
Independent writeback, deletion, inherited setter and lexer controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortHooks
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
open IteratorCells.Id (objectCtor)
open Assignments (ascii)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Arrays.Inside.below
#print axioms JsProof.Objects.Arrays.Inside.unchanged_length
#print axioms JsProof.Objects.Arrays.Inside.same_dispatch
#print axioms JsProof.Objects.Arrays.Inside.ordinary
#print axioms JsProof.Objects.Arrays.Inside.setter
#print axioms JsProof.Test262.ArraySortHooks.lexAll
#print axioms JsProof.Test262.ArraySortHooks.parse
#print axioms JsProof.Test262.ArraySortHooks.verify
#print axioms JsProof.Test262.ArraySortHooks.template_site
#print axioms JsProof.Test262.ArraySortHooks.prepared
#print axioms JsProof.Test262.ArraySortHooks.started
#print axioms JsProof.Test262.ArraySortHooks.logged
#print axioms JsProof.Test262.ArraySortHooks.action
#print axioms JsProof.Test262.ArraySortHooks.called
#print axioms JsProof.Test262.ArraySortHooks.written
#print axioms JsProof.Test262.ArraySortHooks.getter_body
#print axioms JsProof.Test262.ArraySortHooks.setter_body
#print axioms JsProof.Test262.ArraySortHooks.erased
#print axioms JsProof.Test262.ArraySortHooks.observation
#print axioms JsProof.Test262.ArraySortHooks.all_checks
#print axioms JsProof.Test262.ArraySortHooks.completed
#print axioms JsProof.Test262.ArraySortHooks.phases
#print axioms JsProof.Test262.ArraySortHooks.sound
#print axioms JsProof.Test262.ArraySortHooks.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem setterAndDeletion : sample "const logs=[];Object.defineProperty(Object.prototype,\"2\",{get(){logs.push(\"read\");return 8;},set(v){logs.push(`write ${v}`);}});const array=[9,3,,2,,1];array.sort();assert.sameValue(logs[0],\"read\");assert.sameValue(logs[1],\"write 3\");assert.sameValue(logs.length,2);assert.sameValue(array[0],1);assert.sameValue(\"2\" in array,true);assert.sameValue(array.hasOwnProperty(\"2\"),false);assert.sameValue(array[3],8);assert.sameValue(array[4],9);assert.sameValue(\"5\" in array,false);assert.sameValue(array.hasOwnProperty(\"5\"),false);assert.sameValue(array.length,6);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArraySortHooks.setterAndDeletion

theorem wrongEvent : sample "const logs=[];Object.defineProperty(Object.prototype,\"2\",{get(){logs.push(\"read\");return 8;},set(v){logs.push(`write ${v}`);}});const array=[9,3,,2,,1];array.sort();assert.sameValue(logs[0],\"read\");assert.sameValue(logs[1],\"write 8\");assert.sameValue(logs.length,2);assert.sameValue(array[0],1);assert.sameValue(\"2\" in array,true);assert.sameValue(array.hasOwnProperty(\"2\"),false);assert.sameValue(array[3],8);assert.sameValue(array[4],9);assert.sameValue(\"5\" in array,false);assert.sameValue(array.hasOwnProperty(\"5\"),false);assert.sameValue(array.length,6);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortHooks.wrongEvent

theorem ownSlot : sample "const logs=[];Object.defineProperty(Object.prototype,\"2\",{get(){logs.push(\"read\");return 8;},set(v){logs.push(`write ${v}`);}});const array=[9,3,,2,,1];array.sort();assert.sameValue(logs[0],\"read\");assert.sameValue(logs[1],\"write 3\");assert.sameValue(logs.length,2);assert.sameValue(array[0],1);assert.sameValue(\"2\" in array,true);assert.sameValue(array.hasOwnProperty(\"2\"),true);assert.sameValue(array[3],8);assert.sameValue(array[4],9);assert.sameValue(\"5\" in array,false);assert.sameValue(array.hasOwnProperty(\"5\"),false);assert.sameValue(array.length,6);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortHooks.ownSlot

theorem hiddenKey : sample "const logs=[];Object.defineProperty(Object.prototype,\"2\",{get(){logs.push(\"read\");return 8;},set(v){logs.push(`write ${v}`);}});const array=[9,3,,2,,1];array.sort();assert.sameValue(logs[0],\"read\");assert.sameValue(logs[1],\"write 3\");assert.sameValue(logs.length,2);assert.sameValue(array[0],1);assert.sameValue(\"2\" in array,false);assert.sameValue(array.hasOwnProperty(\"2\"),false);assert.sameValue(array[3],8);assert.sameValue(array[4],9);assert.sameValue(\"5\" in array,false);assert.sameValue(array.hasOwnProperty(\"5\"),false);assert.sameValue(array.length,6);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortHooks.hiddenKey

theorem accessorRead : sample "const logs=[];Object.defineProperty(Object.prototype,\"2\",{get(){logs.push(\"read\");return 8;},set(v){logs.push(`write ${v}`);}});const array=[9,3,,2,,1];array.sort();assert.sameValue(logs[0],\"read\");assert.sameValue(logs[1],\"write 3\");assert.sameValue(logs.length,2);assert.sameValue(array[0],1);assert.sameValue(\"2\" in array,true);assert.sameValue(array.hasOwnProperty(\"2\"),false);assert.sameValue(array[3],8);assert.sameValue(array[4],9);assert.sameValue(\"5\" in array,false);assert.sameValue(array.hasOwnProperty(\"5\"),false);assert.sameValue(array.length,6);assert.sameValue(array[2],8);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortHooks.accessorRead

theorem invalidInterpolation : sample "const logs=[];Object.defineProperty(Object.prototype,\"2\",{get(){logs.push(\"read\");return 8;},set(v){logs.push(`write ${v+1}`);}});const array=[9,3,,2,,1];array.sort();assert.sameValue(logs[0],\"read\");assert.sameValue(logs[1],\"write 3\");assert.sameValue(logs.length,2);assert.sameValue(array[0],1);assert.sameValue(\"2\" in array,true);assert.sameValue(array.hasOwnProperty(\"2\"),false);assert.sameValue(array[3],8);assert.sameValue(array[4],9);assert.sameValue(\"5\" in array,false);assert.sameValue(array.hasOwnProperty(\"5\"),false);assert.sameValue(array.length,6);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortHooks.invalidInterpolation

theorem templateText : sample "const logs=[];Object.defineProperty(Object.prototype,\"2\",{get(){logs.push(\"read\");return 8;},set(v){logs.push(\"write ${v}\");}});const array=[9,3,,2,,1];array.sort();assert.sameValue(logs[0],\"read\");assert.sameValue(logs[1],\"write 3\");assert.sameValue(logs.length,2);assert.sameValue(array[0],1);assert.sameValue(\"2\" in array,true);assert.sameValue(array.hasOwnProperty(\"2\"),false);assert.sameValue(array[3],8);assert.sameValue(array[4],9);assert.sameValue(\"5\" in array,false);assert.sameValue(array.hasOwnProperty(\"5\"),false);assert.sameValue(array.length,6);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortHooks.templateText

theorem shadowWrite : sample "const logs=[];Object.defineProperty(Object.prototype,\"1\",{get(){logs.push(\"read\");return 8;},set(v){logs.push(`write ${v}`);}});const array=[9,,3,2,,1];array.sort();assert.sameValue(logs[0],\"read\");assert.sameValue(logs[1],\"write 3\");assert.sameValue(logs.length,2);assert.sameValue(array[0],1);assert.sameValue(\"2\" in array,true);assert.sameValue(array.hasOwnProperty(\"2\"),false);assert.sameValue(array[3],8);assert.sameValue(array[4],9);assert.sameValue(\"5\" in array,false);assert.sameValue(array.hasOwnProperty(\"5\"),false);assert.sameValue(array.length,6);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortHooks.shadowWrite

theorem getterReturn : sample "const logs=[];Object.defineProperty(Object.prototype,\"2\",{get(){logs.push(\"read\");return\n8;},set(v){logs.push(`write ${v}`);}});const array=[9,3,,2,,1];array.sort();assert.sameValue(logs[0],\"read\");assert.sameValue(logs[1],\"write 3\");assert.sameValue(logs.length,2);assert.sameValue(array[0],1);assert.sameValue(\"2\" in array,true);assert.sameValue(array.hasOwnProperty(\"2\"),false);assert.sameValue(array[3],8);assert.sameValue(array[4],9);assert.sameValue(\"5\" in array,false);assert.sameValue(array.hasOwnProperty(\"5\"),false);assert.sameValue(array.length,6);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArraySortHooks.getterReturn
end JsProof.Test262.ArraySortHooks
