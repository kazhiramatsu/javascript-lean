import Test262ArrayLive
import Test262Reflexivity

/-!
Synthetic callbacks with writes, active method freezing, reduction,
and order-sensitive filtering. Includes negative controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLive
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
open ArrayDelete.Read (location cbHeader)
open ArrayOrder (Monitor)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayLive.lexAll
#print axioms JsProof.Test262.ArrayLive.parse
#print axioms JsProof.Test262.ArrayLive.verify
#print axioms JsProof.Test262.ArrayLive.fn_unique
#print axioms JsProof.Test262.ArrayLive.freeze_run
#print axioms JsProof.Test262.ArrayLive.active
#print axioms JsProof.Test262.ArrayLive.repeat_freeze
#print axioms JsProof.Test262.ArrayLive.method_ready
#print axioms JsProof.Test262.ArrayLive.initial_array
#print axioms JsProof.Test262.ArrayLive.resized
#print axioms JsProof.Test262.ArrayLive.wrapped_entry
#print axioms JsProof.Test262.ArrayLive.updated
#print axioms JsProof.Test262.ArrayLive.live_length
#print axioms JsProof.Test262.ArrayLive.body_called
#print axioms JsProof.Test262.ArrayLive.freezes_method
#print axioms JsProof.Test262.ArrayLive.counts_read
#print axioms JsProof.Test262.ArrayLive.saved
#print axioms JsProof.Test262.ArrayLive.run_iff
#print axioms JsProof.Test262.ArrayLive.verify_iff
#print axioms JsProof.Test262.ArrayLive.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem twice : sample "[7,'b'].forEach(function(){Object.freeze(Array.prototype.forEach);});" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayLive.twice

theorem wrapper : sample "function foo(){[7,'b'].forEach(function(){Object.freeze(Array.prototype.forEach);});}foo();" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayLive.wrapper

theorem stops_at_wrong_method : sample "[7,'b'].forEach(function(){Object.freeze(Array.prototype.every);});" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayLive.stops_at_wrong_method

theorem sees_later : sample "var result=false;var arr=[1,2];function callbackfn(val,Idx,obj){arr[1]=9;if(val>=9){result=true;}}arr.forEach(callbackfn);assert(result);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayLive.sees_later

theorem too_late : sample "var result=false;var arr=[1,2];function callbackfn(val,Idx,obj){arr[0]=9;if(val>=9){result=true;}}arr.forEach(callbackfn);assert(result);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayLive.too_late

theorem fills : sample "var calledForThree=false;function callbackfn(val,idx,obj){arr[2]=4;if(val!==1)calledForThree=true;return false;}var arr=[1,1,,];var val=arr.some(callbackfn);assert(calledForThree);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayLive.fills

theorem stopped : sample "var calledForThree=false;function callbackfn(val,idx,obj){arr[2]=4;if(val!==1)calledForThree=true;return true;}var arr=[1,1,,];var val=arr.some(callbackfn);assert(calledForThree);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayLive.stopped

theorem own : sample "var storeProtoLength;function callbackfn(prevVal,curVal,idx,obj){return (obj.length===1);}storeProtoLength=Array.prototype.length;Array.prototype.length=3;assert.sameValue([4].reduce(callbackfn,1),true);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayLive.own

theorem inherited_only : sample "var storeProtoLength;function callbackfn(prevVal,curVal,idx,obj){return (obj.length===3);}storeProtoLength=Array.prototype.length;Array.prototype.length=3;assert.sameValue([4].reduce(callbackfn,1),true);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayLive.inherited_only

theorem augmented : sample "var initialValue=10;function callbackfn(accum,val,idx,obj){accum+=val;return accum;}assert.sameValue([3,7,2].reduceRight(callbackfn,initialValue),22);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayLive.augmented

theorem asi : sample "var initialValue=10;function callbackfn(accum,val,idx,obj){accum+=val;return\naccum;}assert.sameValue([3,7,2].reduceRight(callbackfn,initialValue),22);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayLive.asi

theorem positions : sample "var toIndex=[];var called=2;function callbackfn(val,idx,obj){called++;if(toIndex[idx]===undefined){if(idx!==0&&toIndex[idx-1]===undefined){return false;}toIndex[idx]=4;return true;}else{return false;}}var newArr=[1,,3].filter(callbackfn,undefined);assert.sameValue(newArr.length,1);assert.sameValue(called,4);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayLive.positions

theorem expected_counter : sample "var toIndex=[];var called=2;function callbackfn(val,idx,obj){called++;if(toIndex[idx]===undefined){if(idx!==0&&toIndex[idx-1]===undefined){return false;}toIndex[idx]=4;return true;}else{return false;}}var newArr=[1,,3].filter(callbackfn,undefined);assert.sameValue(newArr.length,1);assert.sameValue(called,3);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayLive.expected_counter
end JsProof.Test262.ArrayLive
