import Test262ArrayBarrier
import Test262Reflexivity

/-!
Synthetic blocked array shrinks with independent strict controls,
forward and reverse traversal, seeds and unsupported keys.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBarrier
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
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
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open IteratorCells (plain literal)
open ArrayCallback (Event)
open Properties (Fields)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayBarrier.lexAll
#print axioms JsProof.Test262.ArrayBarrier.parse
#print axioms JsProof.Test262.ArrayBarrier.verify
#print axioms JsProof.Test262.ArrayBarrier.recorded
#print axioms JsProof.Test262.ArrayBarrier.installed
#print axioms JsProof.Test262.ArrayBarrier.setup
#print axioms JsProof.Test262.ArrayBarrier.saved
#print axioms JsProof.Test262.ArrayBarrier.trigger_receiver
#print axioms JsProof.Test262.ArrayBarrier.retained_receiver
#print axioms JsProof.Test262.ArrayBarrier.shrink_result
#print axioms JsProof.Test262.ArrayBarrier.barrier_get
#print axioms JsProof.Test262.ArrayBarrier.write_result
#print axioms JsProof.Test262.ArrayBarrier.evaluate_iff
#print axioms JsProof.Test262.ArrayBarrier.event_callback
#print axioms JsProof.Test262.ArrayBarrier.allocated
#print axioms JsProof.Test262.ArrayBarrier.retained_snapshot
#print axioms JsProof.Test262.ArrayBarrier.event_witness
#print axioms JsProof.Test262.ArrayBarrier.seen
#print axioms JsProof.Test262.ArrayBarrier.stopped
#print axioms JsProof.Test262.ArrayBarrier.complete
#print axioms JsProof.Test262.ArrayBarrier.partial_effect
#print axioms JsProof.Test262.ArrayBarrier.sound
#print axioms JsProof.Test262.ArrayBarrier.passOne

def sample (s : String) (strict : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify (some strict))
  | _ => false

theorem stopAfter : sample "function callbackfn(val,idx,obj){if(idx===2&&val===\"X\"){return true;}else{return false;}}var arr=[8,7,6,5];Object.defineProperty(arr,\"2\",{get:function(){return \"X\";},configurable:false});Object.defineProperty(arr,\"1\",{get:function(){arr.length=1;return 2;},configurable:true});assert(arr.some(callbackfn));" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayBarrier.stopAfter

theorem stopEvery : sample "function callbackfn(val,idx,obj){if(idx===2&&val===\"X\"){return false;}else{return true;}}var arr=[8,7,6,5];Object.defineProperty(arr,\"2\",{get:function(){return \"X\";},configurable:false});Object.defineProperty(arr,\"0\",{get:function(){arr.length=1;return 2;},configurable:true});assert.sameValue(arr.every(callbackfn),false);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayBarrier.stopEvery

theorem flagAfter : sample "var testResult=false;function callbackfn(val,idx,obj){if(idx===2&&val===\"X\"){testResult=true;}}var arr=[8,7,6,5];Object.defineProperty(arr,\"2\",{get:function(){return \"X\";},configurable:false});Object.defineProperty(arr,\"1\",{get:function(){arr.length=1;return 2;},configurable:true});arr.forEach(callbackfn);assert(testResult);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayBarrier.flagAfter

theorem seedGetter : sample "var testResult=false;function callbackfn(accum,val,idx,obj){if(idx===2&&val===\"X\"){testResult=true;}}var arr=[8,7,6,5];Object.defineProperty(arr,\"2\",{get:function(){return \"X\";},configurable:false});Object.defineProperty(arr,\"0\",{get:function(){arr.length=1;return 2;},configurable:true});arr.reduce(callbackfn);assert(testResult);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayBarrier.seedGetter

theorem reverseGetter : sample "var testResult=false;function callbackfn(prevVal,curVal,idx,obj){if(idx===2&&curVal===\"X\"){testResult=true;}}var arr=[8,7,6,5];Object.defineProperty(arr,\"2\",{get:function(){return \"X\";},configurable:false});Object.defineProperty(arr,\"3\",{get:function(){arr.length=1;return 2;},configurable:true});arr.reduceRight(callbackfn,5);assert(testResult);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayBarrier.reverseGetter

theorem capturedSize : sample "function callbackfn(val,idx,obj){if(idx===2&&val===\"X\"){return true;}else{return false;}}var arr=[8,7,6,5];Object.defineProperty(arr,\"2\",{get:function(){return \"X\";},configurable:false});Object.defineProperty(arr,\"1\",{get:function(){arr.length=1;return 2;},configurable:true});var testResult=arr.map(callbackfn);assert.sameValue(testResult.length,4);assert.sameValue(testResult[2],true);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayBarrier.capturedSize

theorem filteredEnd : sample "function callbackfn(val,idx,obj){return true;}var arr=[8,7,6,5];Object.defineProperty(arr,\"2\",{get:function(){return \"X\";},configurable:false});Object.defineProperty(arr,\"1\",{get:function(){arr.length=1;return 2;},configurable:true});var newArr=arr.filter(callbackfn);assert.sameValue(newArr.length,3);assert.sameValue(newArr[2],\"X\");" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayBarrier.filteredEnd

theorem unlocked : sample "function callbackfn(val,idx,obj){if(idx===2&&val===\"X\"){return true;}else{return false;}}var arr=[8,7,6,5];Object.defineProperty(arr,\"2\",{get:function(){return \"X\";},configurable:true});Object.defineProperty(arr,\"1\",{get:function(){arr.length=1;return 2;},configurable:true});assert(arr.some(callbackfn));" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBarrier.unlocked

theorem stringIndex : sample "function callbackfn(val,idx,obj){if(idx===2&&val===\"X\"){return true;}else{return false;}}var arr=[8,7,6,5];Object.defineProperty(arr,\"02\",{get:function(){return \"X\";},configurable:false});Object.defineProperty(arr,\"1\",{get:function(){arr.length=1;return 2;},configurable:true});assert(arr.some(callbackfn));" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBarrier.stringIndex

theorem wrongGoal : sample "function callbackfn(val,idx,obj){if(idx===2&&val===\"X\"){return true;}else{return false;}}var arr=[8,7,6,5];Object.defineProperty(arr,\"2\",{get:function(){return \"X\";},configurable:false});Object.defineProperty(arr,\"1\",{get:function(){arr.length=1;return 2;},configurable:true});var testResult=arr.map(callbackfn);assert.sameValue(testResult.length,3);assert.sameValue(testResult[2],true);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBarrier.wrongGoal

theorem wrongSlot : sample "function callbackfn(val,idx,obj){return true;}var arr=[8,7,6,5];Object.defineProperty(arr,\"2\",{get:function(){return \"X\";},configurable:false});Object.defineProperty(arr,\"1\",{get:function(){arr.length=1;return 2;},configurable:true});var newArr=arr.filter(callbackfn);assert.sameValue(newArr.length,3);assert.sameValue(newArr[1],\"X\");" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBarrier.wrongSlot

theorem splitReturn : sample "var testResult=false;function callbackfn(accum,val,idx,obj){if(idx===2&&val===\"X\"){testResult=true;}}var arr=[8,7,6,5];Object.defineProperty(arr,\"2\",{get:function(){return \"X\";},configurable:false});Object.defineProperty(arr,\"0\",{get:function(){arr.length=1;return\n2;},configurable:true});arr.reduce(callbackfn);assert(testResult);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBarrier.splitReturn

theorem lateRead : sample "var testResult=false;function callbackfn(prevVal,curVal,idx,obj){if(idx===2&&curVal===\"X\"){testResult=true;}}var arr=[8,7,6,5];Object.defineProperty(arr,\"2\",{get:function(){return \"X\";},configurable:false});Object.defineProperty(arr,\"0\",{get:function(){arr.length=1;return 2;},configurable:true});arr.reduceRight(callbackfn,5);assert(testResult);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBarrier.lateRead

theorem addedEffect : sample "function callbackfn(val,idx,obj){if(idx===2&&val===\"X\"){return true;}else{return false;}}var arr=[8,7,6,5];Object.defineProperty(arr,\"2\",{get:function(){return \"X\";},configurable:false});Object.defineProperty(arr,\"1\",{get:function(){arr.length=1;return 2;},configurable:true});var testResult=arr.map(callbackfn);assert.sameValue(testResult.length,4);assert.sameValue(testResult[2],true);arr.length=0;" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayBarrier.addedEffect

#print axioms JsProof.Objects.Arrays.Barrier.evidence
#print axioms JsProof.Objects.Arrays.Barrier.writable
#print axioms JsProof.Objects.Arrays.Barrier.Evidence.sets
#print axioms JsProof.Objects.Arrays.Barrier.Evidence.both
#print axioms JsProof.Objects.Arrays.Barrier.Evidence.retains

theorem only_sloppy (p : Program) : verify (some true) p = false ∧ verify none p = false :=
  ⟨rfl,rfl⟩
#print axioms JsProof.Test262.ArrayBarrier.only_sloppy
end JsProof.Test262.ArrayBarrier
