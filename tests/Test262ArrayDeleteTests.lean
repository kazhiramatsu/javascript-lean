import Test262ArrayDelete
import Test262Reflexivity

/-!
Synthetic deletion checks for exposure, holes, counter-dependent erasure,
right-to-left reduction, endpoint errors and cleanup.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayDelete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayDelete.lexAll
#print axioms JsProof.Test262.ArrayDelete.parse
#print axioms JsProof.Test262.ArrayDelete.verify
#print axioms JsProof.Test262.ArrayDelete.Read.no_adjacent_delete
#print axioms JsProof.Test262.ArrayDelete.written
#print axioms JsProof.Test262.ArrayDelete.Written.visible
#print axioms JsProof.Test262.ArrayDelete.erased
#print axioms JsProof.Test262.ArrayDelete.remove_iff
#print axioms JsProof.Test262.ArrayDelete.Removed.length
#print axioms JsProof.Test262.ArrayDelete.chain_order
#print axioms JsProof.Test262.ArrayDelete.extended
#print axioms JsProof.Test262.ArrayDelete.cleaned
#print axioms JsProof.Test262.ArrayDelete.setup_iff
#print axioms JsProof.Test262.ArrayDelete.checked_count
#print axioms JsProof.Test262.ArrayDelete.invoke_order
#print axioms JsProof.Test262.ArrayDelete.returns_sum
#print axioms JsProof.Test262.ArrayDelete.returns_current
#print axioms JsProof.Test262.ArrayDelete.event_body
#print axioms JsProof.Test262.ArrayDelete.no_seed
#print axioms JsProof.Test262.ArrayDelete.slot_claims
#print axioms JsProof.Test262.ArrayDelete.both_checks
#print axioms JsProof.Test262.ArrayDelete.run_iff
#print axioms JsProof.Test262.ArrayDelete.verify_iff
#print axioms JsProof.Test262.ArrayDelete.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem exposed : sample "function callbackfn(val,idx,obj){delete srcArr[1];if(val>2)return 9;else return 0;}Array.prototype[1]=4;var srcArr=[2,1];var resArr=srcArr.map(callbackfn);delete Array.prototype[1];assert.sameValue(resArr.length,2);assert.sameValue(resArr[0],0);assert.sameValue(resArr[1],9);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayDelete.exposed

theorem old_value : sample "function callbackfn(val,idx,obj){delete srcArr[1];if(val>2)return 9;else return 0;}Array.prototype[1]=4;var srcArr=[2,1];var resArr=srcArr.map(callbackfn);delete Array.prototype[1];assert.sameValue(resArr.length,2);assert.sameValue(resArr[0],0);assert.sameValue(resArr[1],0);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayDelete.old_value

theorem counts : sample "var callCnt=1;function callbackfn(val,idx,obj){if(callCnt==1)delete arr[1];callCnt++;}var arr=[0,5];arr.forEach(callbackfn)\nassert.sameValue(callCnt,2);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayDelete.counts

theorem not_asi : sample "var callCnt=1;function callbackfn(val,idx,obj){if(callCnt==1)delete arr[1];callCnt++;}var arr=[0,5];arr.forEach(callbackfn) assert.sameValue(callCnt,2);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayDelete.not_asi

theorem sum_right : sample "function callbackfn(prevVal,curVal,idx,obj){delete arr[0];return prevVal+curVal;}Array.prototype[0]='Z';var arr=['x',5,2];var res=arr.reduceRight(callbackfn);delete Array.prototype[0];assert.sameValue(res,'7Z');" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayDelete.sum_right

theorem unseeded : sample "function callbackfn(prevVal,curVal,idx,obj){}var arr=[3,,9];delete arr[0];delete arr[2];assert.throws(TypeError,function(){arr.reduce(callbackfn);});" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayDelete.unseeded

theorem seeded : sample "function callbackfn(prevVal,curVal,idx,obj){}var arr=[3,,9];delete arr[2];assert.throws(TypeError,function(){arr.reduce(callbackfn);});" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayDelete.seeded

theorem inherited : sample "var arr=[,,];try{Array.prototype[0]=undefined;arr.reduceRight(function(){});}finally{delete Array.prototype[0];}" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayDelete.inherited

theorem no_inherited : sample "var arr=[,,];try{Array.prototype[4]=undefined;arr.reduceRight(function(){});}finally{delete Array.prototype[4];}" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayDelete.no_inherited

theorem undefined_present : sample "var callCnt=0;function callbackfn(prevVal,curVal,idx,obj){callCnt++;return curVal;}var arr=new Array(4);arr[2]=arr[3]=undefined;assert.sameValue(arr.reduce(callbackfn),undefined);assert.sameValue(callCnt,1);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayDelete.undefined_present

theorem same_index : sample "var callCnt=0;function callbackfn(prevVal,curVal,idx,obj){callCnt++;return curVal;}var arr=new Array(4);arr[2]=arr[2]=undefined;assert.sameValue(arr.reduce(callbackfn),undefined);assert.sameValue(callCnt,1);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayDelete.same_index

theorem equality : sample "function callbackfn(val,Idx,obj){delete arr[1];if(val==42)return false;else return true;}Array.prototype[1]=42;var arr=[0,0];var res=arr.every(callbackfn);delete Array.prototype[1];assert.sameValue(res,false);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayDelete.equality

theorem wrong_cleanup : sample "function callbackfn(val,Idx,obj){delete arr[1];if(val==42)return false;else return true;}Array.prototype[1]=42;var arr=[0,0];var res=arr.every(callbackfn);delete Array.prototype[0];assert.sameValue(res,false);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayDelete.wrong_cleanup

#print axioms JsProof.Objects.ArrayCallback.VisitDelete.length_frame
#print axioms JsProof.Objects.ArrayCallback.VisitDelete.parent
#print axioms JsProof.Objects.ArrayCallback.VisitDelete.exposed
#print axioms JsProof.Objects.ArrayCallback.VisitDelete.hole
#print axioms JsProof.Objects.ArrayCallback.VisitDelete.delete_visible
#print axioms JsProof.Objects.ArrayCallback.Holes.pass
#print axioms JsProof.Objects.ArrayCallback.Holes.untouched
#print axioms JsProof.Objects.ArrayCallback.Holes.unseeded
#print axioms JsProof.Objects.ArrayCallback.Holes.present_undefined
end JsProof.Test262.ArrayDelete
