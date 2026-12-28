import Test262ArrayOrder
import Test262Reflexivity

/-!
Forward and reverse order monitors, failed predecessor checks, counts,
independent array observations and malformed postfix updates.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOrder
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
open Compound.ArithmeticNumber (sum)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayOrder.lexAll
#print axioms JsProof.Test262.ArrayOrder.parse
#print axioms JsProof.Test262.ArrayOrder.verify
#print axioms JsProof.Test262.ArrayOrder.Read.no_split_post
#print axioms JsProof.Test262.ArrayOrder.two_arrays
#print axioms JsProof.Test262.ArrayOrder.last_read
#print axioms JsProof.Test262.ArrayOrder.decremented
#print axioms JsProof.Test262.ArrayOrder.bumped
#print axioms JsProof.Test262.ArrayOrder.inspected
#print axioms JsProof.Test262.ArrayOrder.marked
#print axioms JsProof.Test262.ArrayOrder.Marked.frame
#print axioms JsProof.Test262.ArrayOrder.Marked.visible
#print axioms JsProof.Test262.ArrayOrder.unseen
#print axioms JsProof.Test262.ArrayOrder.left_start
#print axioms JsProof.Test262.ArrayOrder.right_start
#print axioms JsProof.Test262.ArrayOrder.repeated
#print axioms JsProof.Test262.ArrayOrder.first_visit
#print axioms JsProof.Test262.ArrayOrder.stop_skips
#print axioms JsProof.Test262.ArrayOrder.save_continues
#print axioms JsProof.Test262.ArrayOrder.normal_writes
#print axioms JsProof.Test262.ArrayOrder.position_exact
#print axioms JsProof.Test262.ArrayOrder.countdown_matches
#print axioms JsProof.Test262.ArrayOrder.countdown_fails
#print axioms JsProof.Test262.ArrayOrder.normal_body
#print axioms JsProof.Test262.ArrayOrder.plan_index
#print axioms JsProof.Test262.ArrayOrder.callback_at
#print axioms JsProof.Test262.ArrayOrder.ordered
#print axioms JsProof.Test262.ArrayOrder.ordered_result
#print axioms JsProof.Test262.ArrayOrder.slot_claims
#print axioms JsProof.Test262.ArrayOrder.run_iff
#print axioms JsProof.Test262.ArrayOrder.verify_iff
#print axioms JsProof.Test262.ArrayOrder.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem everyCount : sample "var called=1;var kIndex=[];function callbackfn(val,idx,obj){called++;if(typeof kIndex[idx]==='undefined'){if(idx!==0&&typeof kIndex[idx-1]==='undefined'){return false;}kIndex[idx]=8;return true;}else{return false;}}assert([7,'A',-8].every(callbackfn,undefined));assert.sameValue(called,4);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.everyCount

theorem filterEmpty : sample "var kIndex=[];var called=1;function callbackfn(val,idx,obj){called++;if(kIndex[idx]===undefined){if(idx!==0&&kIndex[idx-1]===undefined){return true;}kIndex[idx]=8;return false;}else{return true;}}var newArr=[7,'A',-8].filter(callbackfn,undefined);assert.sameValue(newArr.length,0);assert.sameValue(called,4);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.filterEmpty

theorem eachMark : sample "var result=true;var kIndex=[];function callbackfn(val,idx,obj){if(typeof kIndex[idx]==='undefined'){if(idx!==0&&typeof kIndex[idx-1]==='undefined'){result=false;}kIndex[idx]=8;}else{result=false;}}[7,'A',-8].forEach(callbackfn,undefined);assert(result);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.eachMark

theorem mapMarks : sample "var kIndex=[];function callbackfn(val,idx,obj){if(typeof kIndex[idx]==='undefined'){if(idx!==0&&typeof kIndex[idx-1]==='undefined'){return true;}kIndex[idx]=8;return false;}else{return true;}}var testResult=[7,'A',-8].map(callbackfn);assert.sameValue(testResult.length,3);assert.sameValue(testResult[1],false);assert.sameValue(testResult[2],false);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.mapMarks

theorem foldOrder : sample "var result=true;var kIndex=[];var called=1;function callbackfn(prevVal,curVal,idx,obj){called++;if(typeof kIndex[idx]==='undefined'){if(idx!==0&&typeof kIndex[idx-1]==='undefined'){result=false;}kIndex[idx]=8;}else{result=false;}}[7,'A',-8].reduce(callbackfn,2);assert(result);assert.sameValue(called,4);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.foldOrder

theorem backwardSlots : sample "var arr=[7,'A',-8];var kIndex=[];var result=true;var called=1;function callbackfn(preVal,curVal,idx,o){called++;if(typeof kIndex[idx]==='undefined'){if(idx!==arr.length-1&&typeof kIndex[idx+1]==='undefined'){result=false;}kIndex[idx]=8;}else{result=false;}}arr.reduceRight(callbackfn,8);assert(result);assert.sameValue(called,4);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.backwardSlots

theorem someAbsent : sample "var kIndex=[];function callbackfn(val,idx,obj){if(typeof kIndex[idx]==='undefined'){if(idx!==0&&typeof kIndex[idx-1]==='undefined'){return true;}kIndex[idx]=8;return false;}else{return true;}}assert.sameValue([7,'A',-8].some(callbackfn,undefined),false);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.someAbsent

theorem cursorRight : sample "var arr=[7,'A',-8];var lastIdx=arr.length-1;var accessed=false;var result=true;function callbackfn(prevVal,curVal,idx,obj){accessed=true;if(lastIdx!==idx){result=false;}else{lastIdx--;}}arr.reduceRight(callbackfn,6);assert(result);assert(accessed);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.cursorRight

theorem wrongCount : sample "var called=1;var kIndex=[];function callbackfn(val,idx,obj){called++;if(typeof kIndex[idx]==='undefined'){if(idx!==0&&typeof kIndex[idx-1]==='undefined'){return false;}kIndex[idx]=8;return true;}else{return false;}}assert([7,'A',-8].every(callbackfn,undefined));assert.sameValue(called,3);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.wrongCount

theorem postSplit : sample "var kIndex=[];var called=1;function callbackfn(val,idx,obj){called\n++;if(kIndex[idx]===undefined){if(idx!==0&&kIndex[idx-1]===undefined){return true;}kIndex[idx]=8;return false;}else{return true;}}var newArr=[7,'A',-8].filter(callbackfn,undefined);assert.sameValue(newArr.length,0);assert.sameValue(called,4);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.postSplit

theorem missedStep : sample "var result=true;var kIndex=[];function callbackfn(val,idx,obj){if(typeof kIndex[idx]==='undefined'){if(idx!==0&&typeof kIndex[idx-1]==='undefined'){result=false;}kIndex[idx]=8;}else{result=false;}}[1,,2].forEach(callbackfn,undefined);assert(result);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.missedStep

theorem observedGap : sample "var kIndex=[];function callbackfn(val,idx,obj){if(typeof kIndex[idx]==='undefined'){if(idx!==0&&typeof kIndex[idx-1]==='undefined'){return true;}kIndex[idx]=8;return false;}else{return true;}}assert.sameValue([,2].some(callbackfn,undefined),true);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.observedGap

theorem incorrectMap : sample "var kIndex=[];function callbackfn(val,idx,obj){if(typeof kIndex[idx]==='undefined'){if(idx!==0&&typeof kIndex[idx-1]==='undefined'){return true;}kIndex[idx]=8;return false;}else{return true;}}var testResult=[7,'A',-8].map(callbackfn);assert.sameValue(testResult.length,3);assert.sameValue(testResult[1],true);assert.sameValue(testResult[2],false);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.incorrectMap

theorem noInitial : sample "var result=true;var kIndex=[];var called=1;function callbackfn(prevVal,curVal,idx,obj){called++;if(typeof kIndex[idx]==='undefined'){if(idx!==0&&typeof kIndex[idx-1]==='undefined'){result=false;}kIndex[idx]=8;}else{result=false;}}[7,'A',-8].reduce(callbackfn);assert(result);assert.sameValue(called,4);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.noInitial

theorem reversedGap : sample "var arr=[1,,2];var kIndex=[];var result=true;var called=1;function callbackfn(preVal,curVal,idx,o){called++;if(typeof kIndex[idx]==='undefined'){if(idx!==arr.length-1&&typeof kIndex[idx+1]==='undefined'){result=false;}kIndex[idx]=8;}else{result=false;}}arr.reduceRight(callbackfn,8);assert(result);assert.sameValue(called,3);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.reversedGap

theorem badIndex : sample "var arr=[7,'A',-8];var kIndex=[];var result=true;var called=1;function callbackfn(preVal,curVal,idx,o){called++;if(typeof kIndex[idx]==='undefined'){if(idx!==arr.length-1&&typeof kIndex[idx-1]==='undefined'){result=false;}kIndex[idx]=8;}else{result=false;}}arr.reduceRight(callbackfn,8);assert(result);assert.sameValue(called,4);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.badIndex

theorem badSplit : sample "var arr=[7,'A',-8];var lastIdx=arr.length-1;var accessed=false;var result=true;function callbackfn(prevVal,curVal,idx,obj){accessed=true;if(lastIdx!==idx){result=false;}else{lastIdx\n--;}}arr.reduceRight(callbackfn,6);assert(result);assert(accessed);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.badSplit

theorem lastSkip : sample "var arr=[1,,2];var lastIdx=arr.length-1;var accessed=false;var result=true;function callbackfn(prevVal,curVal,idx,obj){accessed=true;if(lastIdx!==idx){result=false;}else{lastIdx--;}}arr.reduceRight(callbackfn,6);assert(result);assert(accessed);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.lastSkip

theorem badEnd : sample "var arr=[7,'A',-8];var lastIdx=arr.length-1;var accessed=false;var result=true;function callbackfn(prevVal,curVal,idx,obj){accessed=true;if(lastIdx!==idx){result=false;}else{lastIdx--;}}arr.reduceRight(callbackfn,6);assert(result);assert(accessed);result=false;" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayOrder.badEnd

#print axioms JsProof.Objects.ArrayCallback.Visits.position
#print axioms JsProof.Objects.ArrayCallback.Visits.strict_order
#print axioms JsProof.Objects.ArrayCallback.Visits.no_repeat
#print axioms JsProof.Objects.ArrayCallback.prepared_object
end JsProof.Test262.ArrayOrder
