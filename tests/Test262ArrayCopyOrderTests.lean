import Test262ArrayCopyOrder
import Test262Reflexivity

/-!
Independent mutable getter and setter controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCopyOrder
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

open ArrayCopy (Call normal Produced range resolved method compare)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayCopyOrder.lexAll
#print axioms JsProof.Test262.ArrayCopyOrder.parse
#print axioms JsProof.Test262.ArrayCopyOrder.verify
#print axioms JsProof.Test262.ArrayCopyOrder.defined
#print axioms JsProof.Test262.ArrayCopyOrder.fresh_getter
#print axioms JsProof.Test262.ArrayCopyOrder.saved
#print axioms JsProof.Test262.ArrayCopyOrder.changed_iff
#print axioms JsProof.Test262.ArrayCopyOrder.pushed
#print axioms JsProof.Test262.ArrayCopyOrder.setter_call
#print axioms JsProof.Test262.ArrayCopyOrder.normal_return
#print axioms JsProof.Test262.ArrayCopyOrder.entered
#print axioms JsProof.Test262.ArrayCopyOrder.throwing
#print axioms JsProof.Test262.ArrayCopyOrder.alias_after
#print axioms JsProof.Test262.ArrayCopyOrder.run_iff
#print axioms JsProof.Test262.ArrayCopyOrder.actions
#print axioms JsProof.Test262.ArrayCopyOrder.checked_iff
#print axioms JsProof.Test262.ArrayCopyOrder.verify_iff
#print axioms JsProof.Test262.ArrayCopyOrder.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem appending : sample "var arr=[5,6];Object.defineProperty(arr,\"0\",{get(){arr.push(3);return 1;}});assert.compareArray(arr.toSpliced(1,0,0.5),[1,0.5,6]);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopyOrder.appending

theorem stored : sample "var arr=[2,7,8];var zerothElementStorage=arr[0];Object.defineProperty(arr,\"0\",{get(){arr[1]=3;return zerothElementStorage;},set(v){zerothElementStorage=v;}});Object.defineProperty(arr,\"2\",{get(){arr[0]=4;return 6;}});assert.compareArray(arr.toReversed(),[6,7,4]);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopyOrder.stored

theorem skipped : sample "var arrayLike={get 0(){throw new Test262Error();},1:19,length:2,};var result=Array.prototype.toSpliced.call(arrayLike,0,1);assert.compareArray(result,[19]);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopyOrder.skipped

theorem reverseOrder : sample "var order=[];var arrayLike={length:2,get 0(){order.push(5);},get 1(){order.push(6);},};Array.prototype.toReversed.call(arrayLike);assert.compareArray(order,[6,5]);order=[];var arr=[0];Object.defineProperty(arr,0,{get:function(){order.push(8);}});Array.prototype.toReversed.call(arr);assert.compareArray(order,[8]);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopyOrder.reverseOrder

theorem observing : sample "var order=[];var arrayLike={get 0(){order.push(5);return \"x\"},length:1,};var result=Array.prototype.toSpliced.call(arrayLike,0,0);assert.compareArray(result,[\"x\"]);assert.compareArray(order,[5]);order=[];var arr=[0];Object.defineProperty(arr,0,{get:function(){order.push(8);return 6}});result=Array.prototype.toSpliced.call(arr,0,0);assert.compareArray(result,[6]);assert.compareArray(order,[8]);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopyOrder.observing

theorem unsoundRepeat : sample "var arr=[5,6];Object.defineProperty(arr,\"0\",{get(){arr.push(3);return 1;}});assert.compareArray(arr.toSpliced(1,0,0.5),[1,0.5,6,3]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopyOrder.unsoundRepeat

theorem stale : sample "var arr=[2,7,8];var zerothElementStorage=arr[0];Object.defineProperty(arr,\"0\",{get(){arr[1]=3;return zerothElementStorage;},set(v){zerothElementStorage=v;}});Object.defineProperty(arr,\"2\",{get(){arr[0]=4;return 6;}});assert.compareArray(arr.toReversed(),[6,7,2]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopyOrder.stale

theorem lostSetter : sample "var arr=[2,7,8];var zerothElementStorage=arr[0];Object.defineProperty(arr,\"0\",{get(){arr[1]=3;return zerothElementStorage;}});Object.defineProperty(arr,\"2\",{get(){arr[0]=4;return 6;}});assert.compareArray(arr.toReversed(),[6,7,4]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopyOrder.lostSetter

theorem wrongOrder : sample "var order=[];var arrayLike={length:2,get 0(){order.push(5);},get 1(){order.push(6);},};Array.prototype.toReversed.call(arrayLike);assert.compareArray(order,[5,6]);order=[];var arr=[0];Object.defineProperty(arr,0,{get:function(){order.push(8);}});Array.prototype.toReversed.call(arr);assert.compareArray(order,[8]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopyOrder.wrongOrder

theorem raises : sample "var arrayLike={get 0(){throw new Test262Error();},1:19,length:2,};var result=Array.prototype.toSpliced.call(arrayLike,1,1);assert.compareArray(result,[19]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopyOrder.raises

theorem split : sample "var order=[];var arrayLike={get 0(){order.push(5);return \"x\"},length:1,};var result=Array.prototype.toSpliced.call(arrayLike,0,0);assert.compareArray(result,[\"x\"]);assert.compareArray(order,[5]);order=[];var arr=[0];Object.defineProperty(arr,0,{get:function(){order.push(8);return\n6}});result=Array.prototype.toSpliced.call(arr,0,0);assert.compareArray(result,[6]);assert.compareArray(order,[8]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCopyOrder.split

#print axioms JsProof.Objects.ArrayRange.Copying.transfers
#print axioms JsProof.Objects.ArrayRange.Copying.descending
#print axioms JsProof.Objects.ArrayRange.Copying.cut
#print axioms JsProof.Objects.ArrayRange.Copying.substitute
end JsProof.Test262.ArrayCopyOrder
