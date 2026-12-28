import Test262ArrayConcatAccess
import Test262Reflexivity

/-!
Independent getter labels and callback, order and rebinding controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatAccess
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
open ArrayConcatItems (arguments)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.ArrayConcat.Order.begin_after_ctor

#print axioms JsProof.Objects.ArrayConcat.Order.empty
#print axioms JsProof.Objects.ArrayConcat.Order.whole

#print axioms JsProof.Objects.ArrayConcat.Order.one

#print axioms JsProof.Test262.ArrayConcatAccess.lexAll
#print axioms JsProof.Test262.ArrayConcatAccess.parse
#print axioms JsProof.Test262.ArrayConcatAccess.verify
#print axioms JsProof.Test262.ArrayConcatAccess.reset
#print axioms JsProof.Test262.ArrayConcatAccess.available
#print axioms JsProof.Test262.ArrayConcatAccess.array
#print axioms JsProof.Test262.ArrayConcatAccess.defined
#print axioms JsProof.Test262.ArrayConcatAccess.installed
#print axioms JsProof.Test262.ArrayConcatAccess.ordinary_keys
#print axioms JsProof.Test262.ArrayConcatAccess.resolved
#print axioms JsProof.Test262.ArrayConcatAccess.emitted
#print axioms JsProof.Test262.ArrayConcatAccess.called
#print axioms JsProof.Test262.ArrayConcatAccess.prepared
#print axioms JsProof.Test262.ArrayConcatAccess.measured
#print axioms JsProof.Test262.ArrayConcatAccess.inspected
#print axioms JsProof.Test262.ArrayConcatAccess.ordered
#print axioms JsProof.Test262.ArrayConcatAccess.wrote_to
#print axioms JsProof.Test262.ArrayConcatAccess.two_pushes
#print axioms JsProof.Test262.ArrayConcatAccess.observed
#print axioms JsProof.Test262.ArrayConcatAccess.phase_done
#print axioms JsProof.Test262.ArrayConcatAccess.completed
#print axioms JsProof.Test262.ArrayConcatAccess.sound
#print axioms JsProof.Test262.ArrayConcatAccess.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem records : sample "var calls=[];var descConstructor={get:function(){calls.push(\"first\");return Array;},configurable:true};var descSpreadable={get:function(){calls.push(\"next\");},configurable:true};var arr1=[];Object.defineProperty(arr1,\"constructor\",descConstructor);Object.defineProperty(arr1,Symbol.isConcatSpreadable,descSpreadable);assert.compareArray(arr1.concat(8),[8]);assert.compareArray(calls,[\"first\",\"next\"]);calls=[];var arr2=[];var arg={};Object.defineProperty(arr2,\"constructor\",descConstructor);Object.defineProperty(arg,Symbol.isConcatSpreadable,descSpreadable);assert.compareArray(arr2.concat(arg),[arg]);assert.compareArray(calls,[\"first\",\"next\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatAccess.records

theorem orderMatters : sample "var calls=[];var descConstructor={get:function(){calls.push(\"first\");return Array;},configurable:true};var descSpreadable={get:function(){calls.push(\"next\");},configurable:true};var arr1=[];Object.defineProperty(arr1,\"constructor\",descConstructor);Object.defineProperty(arr1,Symbol.isConcatSpreadable,descSpreadable);assert.compareArray(arr1.concat(8),[8]);assert.compareArray(calls,[\"next\",\"first\"]);calls=[];var arr2=[];var arg={};Object.defineProperty(arr2,\"constructor\",descConstructor);Object.defineProperty(arg,Symbol.isConcatSpreadable,descSpreadable);assert.compareArray(arr2.concat(arg),[arg]);assert.compareArray(calls,[\"first\",\"next\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatAccess.orderMatters

theorem wrongItem : sample "var calls=[];var descConstructor={get:function(){calls.push(\"first\");return Array;},configurable:true};var descSpreadable={get:function(){calls.push(\"next\");},configurable:true};var arr1=[];Object.defineProperty(arr1,\"constructor\",descConstructor);Object.defineProperty(arr1,Symbol.isConcatSpreadable,descSpreadable);assert.compareArray(arr1.concat(8),[9]);assert.compareArray(calls,[\"first\",\"next\"]);calls=[];var arr2=[];var arg={};Object.defineProperty(arr2,\"constructor\",descConstructor);Object.defineProperty(arg,Symbol.isConcatSpreadable,descSpreadable);assert.compareArray(arr2.concat(arg),[arg]);assert.compareArray(calls,[\"first\",\"next\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatAccess.wrongItem

theorem lostRebinding : sample "var calls=[];var descConstructor={get:function(){calls.push(\"first\");return Array;},configurable:true};var descSpreadable={get:function(){calls.push(\"next\");},configurable:true};var arr1=[];Object.defineProperty(arr1,\"constructor\",descConstructor);Object.defineProperty(arr1,Symbol.isConcatSpreadable,descSpreadable);assert.compareArray(arr1.concat(8),[8]);assert.compareArray(calls,[\"first\",\"next\"]);var arr2=[];var arg={};Object.defineProperty(arr2,\"constructor\",descConstructor);Object.defineProperty(arg,Symbol.isConcatSpreadable,descSpreadable);assert.compareArray(arr2.concat(arg),[arg]);assert.compareArray(calls,[\"first\",\"next\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatAccess.lostRebinding

theorem noASI : sample "var calls=[];var descConstructor={get:function(){calls.push(\"first\");return\nArray;},configurable:true};var descSpreadable={get:function(){calls.push(\"next\");},configurable:true};var arr1=[];Object.defineProperty(arr1,\"constructor\",descConstructor);Object.defineProperty(arr1,Symbol.isConcatSpreadable,descSpreadable);assert.compareArray(arr1.concat(8),[8]);assert.compareArray(calls,[\"first\",\"next\"]);calls=[];var arr2=[];var arg={};Object.defineProperty(arr2,\"constructor\",descConstructor);Object.defineProperty(arg,Symbol.isConcatSpreadable,descSpreadable);assert.compareArray(arr2.concat(arg),[arg]);assert.compareArray(calls,[\"first\",\"next\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatAccess.noASI

theorem wrongTarget : sample "var calls=[];var descConstructor={get:function(){calls.push(\"first\");return Array;},configurable:true};var descSpreadable={get:function(){calls.push(\"next\");},configurable:true};var arr1=[];Object.defineProperty(arr1,\"constructor\",descConstructor);Object.defineProperty(arr1,Symbol.isConcatSpreadable,descSpreadable);assert.compareArray(arr1.concat(8),[8]);assert.compareArray(calls,[\"first\",\"next\"]);calls=[];var arr2=[];var arg={};Object.defineProperty(arr2,\"constructor\",descConstructor);Object.defineProperty(arr2,Symbol.isConcatSpreadable,descSpreadable);assert.compareArray(arr2.concat(arg),[arg]);assert.compareArray(calls,[\"first\",\"next\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatAccess.wrongTarget

theorem noCallback : sample "var calls=[];var descConstructor={get:function(){calls.push(\"first\");return Array;},configurable:true};var descSpreadable={get:function(){},configurable:true};var arr1=[];Object.defineProperty(arr1,\"constructor\",descConstructor);Object.defineProperty(arr1,Symbol.isConcatSpreadable,descSpreadable);assert.compareArray(arr1.concat(8),[8]);assert.compareArray(calls,[\"first\",\"next\"]);calls=[];var arr2=[];var arg={};Object.defineProperty(arr2,\"constructor\",descConstructor);Object.defineProperty(arg,Symbol.isConcatSpreadable,descSpreadable);assert.compareArray(arr2.concat(arg),[arg]);assert.compareArray(calls,[\"first\",\"next\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatAccess.noCallback

theorem thirdCall : sample "var calls=[];var descConstructor={get:function(){calls.push(\"first\");return Array;},configurable:true};var descSpreadable={get:function(){calls.push(\"next\");},configurable:true};var arr1=[];Object.defineProperty(arr1,\"constructor\",descConstructor);Object.defineProperty(arr1,Symbol.isConcatSpreadable,descSpreadable);assert.compareArray(arr1.concat(8),[8]);assert.compareArray(calls,[\"first\",\"next\"]);calls=[];var arr2=[];var arg={};Object.defineProperty(arr2,\"constructor\",descConstructor);Object.defineProperty(arg,Symbol.isConcatSpreadable,descSpreadable);assert.compareArray(arr2.concat(arg),[arg]);assert.compareArray(calls,[\"first\",\"next\"]);arr2.concat(arg);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatAccess.thirdCall
end JsProof.Test262.ArrayConcatAccess
