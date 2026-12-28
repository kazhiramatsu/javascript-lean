import Test262ArrayConcatClass
import Test262Reflexivity

/-!
Synthetic argument, constructor identity and complete comparison controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatClass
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
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open ArrayConcatCreate (protoKey resolved Resolved resolved_ok)
open Arguments.Apply (callArray Called)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Arguments.Apply.tail
#print axioms JsProof.Objects.Arguments.Apply.visible_list
#print axioms JsProof.Objects.Arguments.Apply.deterministic
#print axioms JsProof.Objects.Arguments.Apply.unique
#print axioms JsProof.Objects.Arguments.Apply.called
#print axioms JsProof.Objects.Arguments.Apply.dropped
#print axioms JsProof.Test262.ArrayConcatClass.lexAll
#print axioms JsProof.Test262.ArrayConcatClass.parse
#print axioms JsProof.Test262.ArrayConcatClass.verify
#print axioms JsProof.Test262.ArrayConcatClass.available
#print axioms JsProof.Test262.ArrayConcatClass.active
#print axioms JsProof.Test262.ArrayConcatClass.bound
#print axioms JsProof.Test262.ArrayConcatClass.constructed
#print axioms JsProof.Test262.ArrayConcatClass.simple_result
#print axioms JsProof.Test262.ArrayConcatClass.unspread
#print axioms JsProof.Test262.ArrayConcatClass.invoked
#print axioms JsProof.Test262.ArrayConcatClass.inspected
#print axioms JsProof.Test262.ArrayConcatClass.completed
#print axioms JsProof.Test262.ArrayConcatClass.sound
#print axioms JsProof.Test262.ArrayConcatClass.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem classCall : sample "class Box{constructor(){Array.apply(this,arguments);}}var obj=new Box(9,8);var result=Array.prototype.concat.call(obj,3,true);assert.sameValue(Array,result.constructor);assert.sameValue(result instanceof Box,false);assert.compareArray(result,[obj,3,true]);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatClass.classCall

theorem arityOne : sample "class Box{constructor(){Array.apply(this,arguments);}}var obj=new Box(4);var result=Array.prototype.concat.call(obj,3,true);assert.sameValue(Array,result.constructor);assert.sameValue(result instanceof Box,false);assert.compareArray(result,[obj,3,true]);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatClass.arityOne

theorem empty : sample "class Box{constructor(){Array.apply(this,arguments);}}var obj=new Box();var result=Array.prototype.concat.call(obj);assert.sameValue(Array,result.constructor);assert.sameValue(result instanceof Box,false);assert.compareArray(result,[obj]);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatClass.empty

theorem negativeInstance : sample "class Box{constructor(){Array.apply(this,arguments);}}var obj=new Box(9,8);var result=Array.prototype.concat.call(obj,3,true);assert.sameValue(Array,result.constructor);assert.sameValue(result instanceof Box,true);assert.compareArray(result,[obj,3,true]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatClass.negativeInstance

theorem badTail : sample "class Box{constructor(){Array.apply(this,arguments);}}var obj=new Box(9,8);var result=Array.prototype.concat.call(obj,3,true);assert.sameValue(Array,result.constructor);assert.sameValue(result instanceof Box,false);assert.compareArray(result,[obj,4,true]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatClass.badTail

theorem returnedArray : sample "class Box{constructor(){return Array.apply(this,arguments);}}var obj=new Box(9,8);var result=Array.prototype.concat.call(obj,3,true);assert.sameValue(Array,result.constructor);assert.sameValue(result instanceof Box,false);assert.compareArray(result,[obj,3,true]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatClass.returnedArray

theorem lostApply : sample "class Box{constructor(){Array.apply(this,null);}}var obj=new Box(9,8);var result=Array.prototype.concat.call(obj,3,true);assert.sameValue(Array,result.constructor);assert.sameValue(result instanceof Box,false);assert.compareArray(result,[obj,3,true]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatClass.lostApply

theorem renamed : sample "class Box{constructor(){Array.apply(this,arguments);}}var obj=new Fresh(9,8);var result=Array.prototype.concat.call(obj,3,true);assert.sameValue(Array,result.constructor);assert.sameValue(result instanceof Box,false);assert.compareArray(result,[obj,3,true]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatClass.renamed

theorem otherFirst : sample "class Box{constructor(){Array.apply(this,arguments);}}var obj=new Box(9,8);var result=Array.prototype.concat.call(obj,3,true);assert.sameValue(Array,result.constructor);assert.sameValue(result instanceof Box,false);assert.compareArray(result,[result,3,true]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatClass.otherFirst

theorem trailing : sample "class Box{constructor(){Array.apply(this,arguments);}}var obj=new Box(9,8);var result=Array.prototype.concat.call(obj,3,true);assert.sameValue(Array,result.constructor);assert.sameValue(result instanceof Box,false);assert.compareArray(result,[obj,3,true]);Array();" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatClass.trailing
end JsProof.Test262.ArrayConcatClass
