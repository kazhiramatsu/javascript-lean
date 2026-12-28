import Test262ArrayHolder
import Test262Reflexivity

/-!
Synthetic observations that distinguish deleting a holder property
from deleting a property through a parameter with the same name.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHolder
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
open ArrayZero (arrayText joinId intrinsic)
open Compound.ArithmeticNumber (sum)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayHolder.lexAll
#print axioms JsProof.Test262.ArrayHolder.parse
#print axioms JsProof.Test262.ArrayHolder.verify
#print axioms JsProof.Test262.ArrayHolder.allocated
#print axioms JsProof.Test262.ArrayHolder.source_created
#print axioms JsProof.Test262.ArrayHolder.stored
#print axioms JsProof.Test262.ArrayHolder.resolved
#print axioms JsProof.Test262.ArrayHolder.event_body
#print axioms JsProof.Test262.ArrayHolder.shadow
#print axioms JsProof.Test262.ArrayHolder.captured
#print axioms JsProof.Test262.ArrayHolder.joined
#print axioms JsProof.Test262.ArrayHolder.output_reads
#print axioms JsProof.Test262.ArrayHolder.observed_own
#print axioms JsProof.Test262.ArrayHolder.observed_type
#print axioms JsProof.Test262.ArrayHolder.observed_text
#print axioms JsProof.Test262.ArrayHolder.run_iff
#print axioms JsProof.Test262.ArrayHolder.verify_iff
#print axioms JsProof.Test262.ArrayHolder.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem local_arg : sample "var obj={};obj.srcArr=[1,3];function callbackfn(val,idx,obj){delete obj.srcArr;if(val>2)return 8;else return 6;}var resArr=obj.srcArr.map(callbackfn);assert.sameValue(resArr.toString(),'6,8');assert.sameValue(obj.hasOwnProperty(\"srcArr\"),true);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHolder.local_arg

theorem other_slot : sample "var obj={};obj.srcArr=[1,3];function callbackfn(val,idx,obj){delete obj.srcArr;if(val>2)return 8;else return 6;}var resArr=obj.srcArr.map(callbackfn);assert.sameValue(resArr.toString(),'6,8');assert.sameValue(obj.hasOwnProperty(\"arr\"),false);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHolder.other_slot

theorem wrong_target : sample "var obj={};obj.srcArr=[1,3];function callbackfn(val,idx,obj){delete obj.srcArr;if(val>2)return 8;else return 6;}var resArr=obj.srcArr.map(callbackfn);assert.sameValue(resArr.toString(),'6,8');assert.sameValue(obj.hasOwnProperty(\"srcArr\"),false);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHolder.wrong_target

theorem wrong_join : sample "var obj={};obj.srcArr=[1,3];function callbackfn(val,idx,obj){delete obj.srcArr;if(val>2)return 8;else return 6;}var resArr=obj.srcArr.map(callbackfn);assert.sameValue(resArr.toString(),'6,9');assert.sameValue(obj.hasOwnProperty(\"srcArr\"),true);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHolder.wrong_join

theorem retain : sample "var o=new Object();o.arr=[3,4];function callbackfn(val,Idx,obj){delete o.arr;if(val===Idx+3)return true;else return false;}assert(o.arr.every(callbackfn));assert.sameValue(o.hasOwnProperty(\"arr\"),false);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHolder.retain

theorem changed_target : sample "var o=new Object();o.arr=[3,4];function callbackfn(val,Idx,obj){delete obj.arr;if(val===Idx+3)return true;else return false;}assert(o.arr.every(callbackfn));assert.sameValue(o.hasOwnProperty(\"arr\"),false);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHolder.changed_target

theorem other_case : sample "var o=new Object();o.arr=[3,4];function callbackfn(val,Idx,obj){delete o.arr;if(val===idx+3)return true;else return false;}assert(o.arr.every(callbackfn));assert.sameValue(o.hasOwnProperty(\"arr\"),false);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHolder.other_case

theorem backward : sample "function callbackfn(prevVal,curVal,idx,obj){delete o.arr;return prevVal+curVal;}var o=new Object();o.arr=['S',4,2];assert.sameValue(o.arr.reduceRight(callbackfn),'6S');assert.sameValue(o.hasOwnProperty('arr'),false);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHolder.backward

theorem forward : sample "function callbackfn(prevVal,curVal,idx,obj){delete o.arr;return prevVal+curVal;}var o=new Object();o.arr=['S',4,2];assert.sameValue(o.arr.reduce(callbackfn),'S42');assert.sameValue(o.hasOwnProperty('arr'),false);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHolder.forward

theorem filtered : sample "var o=new Object();o.srcArr=[2,0,4];function callbackfn(val,idx,obj){delete o.srcArr;if(val>1)return true;else return false;}var resArr=o.srcArr.filter(callbackfn);assert.sameValue(resArr.length,2);assert.sameValue(typeof o.srcArr,'undefined');" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayHolder.filtered

theorem not_missing : sample "var o=new Object();o.srcArr=[2,0,4];function callbackfn(val,idx,obj){delete obj.srcArr;if(val>1)return true;else return false;}var resArr=o.srcArr.filter(callbackfn);assert.sameValue(resArr.length,2);assert.sameValue(typeof o.srcArr,'undefined');" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayHolder.not_missing

#print axioms JsProof.Objects.ArrayCallback.original_receiver
#print axioms JsProof.Objects.ArrayCallback.after_delete
end JsProof.Test262.ArrayHolder
