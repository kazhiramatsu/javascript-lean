import Test262ArrayCreated
import Test262Reflexivity

/-!
Synthetic observations of map and filter output descriptors, writes,
enumeration, deletion, truthy arrays and arithmetic branch selection.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCreated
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
open Compound.ArithmeticNumber (sum product quotient remainder)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayCreated.lexAll
#print axioms JsProof.Test262.ArrayCreated.parse
#print axioms JsProof.Test262.ArrayCreated.verify
#print axioms JsProof.Test262.ArrayCreated.compound
#print axioms JsProof.Test262.ArrayCreated.initial
#print axioms JsProof.Test262.ArrayCreated.allocated
#print axioms JsProof.Test262.ArrayCreated.generic
#print axioms JsProof.Test262.ArrayCreated.predicate_new
#print axioms JsProof.Test262.ArrayCreated.predicate_keeps
#print axioms JsProof.Test262.ArrayCreated.fields_read
#print axioms JsProof.Test262.ArrayCreated.described
#print axioms JsProof.Test262.ArrayCreated.slot_value
#print axioms JsProof.Test262.ArrayCreated.changed
#print axioms JsProof.Test262.ArrayCreated.removed
#print axioms JsProof.Test262.ArrayCreated.own_call
#print axioms JsProof.Test262.ArrayCreated.marked_iff
#print axioms JsProof.Test262.ArrayCreated.order_independent
#print axioms JsProof.Test262.ArrayCreated.enumerated
#print axioms JsProof.Test262.ArrayCreated.finish_iff
#print axioms JsProof.Test262.ArrayCreated.run_iff
#print axioms JsProof.Test262.ArrayCreated.verify_iff
#print axioms JsProof.Test262.ArrayCreated.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem array_truth : sample "function callbackfn(val,idx,obj){return new Array(3);}var newArr=[8,4].filter(callbackfn);assert.sameValue(newArr.length,2);assert.sameValue(newArr[1],4);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCreated.array_truth

theorem original_value : sample "function callbackfn(val,idx,obj){return new Array(3);}var newArr=[8,4].filter(callbackfn);assert.sameValue(newArr.length,2);assert.sameValue(newArr[1],3);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCreated.original_value

theorem writable : sample "function callbackfn(val,idx,obj){return 3;}var obj={1:7,length:3};var newArr=Array.prototype.map.call(obj,callbackfn);var tempVal=newArr[1];newArr[1]+=2;assert.notSameValue(newArr[1],tempVal);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCreated.writable

theorem zero_update : sample "function callbackfn(val,idx,obj){return 3;}var obj={1:7,length:3};var newArr=Array.prototype.map.call(obj,callbackfn);var tempVal=newArr[1];newArr[1]+=0;assert.notSameValue(newArr[1],tempVal);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCreated.zero_update

theorem split_update : sample "function callbackfn(val,idx,obj){return 3;}var obj={1:7,length:3};var newArr=Array.prototype.map.call(obj,callbackfn);var tempVal=newArr[1];newArr[1]+ =2;assert.notSameValue(newArr[1],tempVal);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCreated.split_update

theorem deletion : sample "function callbackfn(val,idx,obj){return 3;}var obj={1:7,length:3};var newArr=Array.prototype.map.call(obj,callbackfn);var tempVal=newArr[1];delete newArr[1];assert.notSameValue(tempVal,undefined);assert.sameValue(newArr[1],undefined);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCreated.deletion

theorem temp_missing : sample "function callbackfn(val,idx,obj){return 3;}var obj={1:7,length:3};var newArr=Array.prototype.map.call(obj,callbackfn);var tempVal=newArr[0];delete newArr[0];assert.notSameValue(tempVal,undefined);assert.sameValue(newArr[0],undefined);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCreated.temp_missing

theorem visible : sample "function callbackfn(val,idx,obj){return 3;}var obj={1:7,length:3};var newArr=Array.prototype.map.call(obj,callbackfn);var prop;var enumerable=false;for(prop in newArr){if(newArr.hasOwnProperty(prop)){if(prop===\"1\"){enumerable=true;}}}assert(enumerable);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCreated.visible

theorem compacted : sample "function callbackfn(val,idx,obj){return 3;}var obj={1:7,length:3};var newArr=Array.prototype.filter.call(obj,callbackfn);var prop;var enumerable=false;for(prop in newArr){if(newArr.hasOwnProperty(prop)){if(prop===\"0\"){enumerable=true;}}}assert(enumerable);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCreated.compacted

theorem hidden : sample "function callbackfn(val,idx,obj){return 3;}var obj={1:7,length:3};var newArr=Array.prototype.map.call(obj,callbackfn);var prop;var enumerable=false;for(prop in newArr){if(newArr.hasOwnProperty(prop)){if(prop===\"length\"){enumerable=true;}}}assert(enumerable);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCreated.hidden

theorem mapped : sample "function callbackfn(val,idx,obj){if(val%3)return(4*val+2);else return(val/3);}var srcArr=[1,6];var resArr=srcArr.map(callbackfn);assert(resArr.length>1);var desc=Object.getOwnPropertyDescriptor(resArr,1);assert.sameValue(desc.value,2);assert.sameValue(desc.writable,true);assert.sameValue(desc.enumerable,true);assert.sameValue(desc.configurable,true);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCreated.mapped

theorem filtered : sample "function callbackfn(val,idx,obj){if(val%3)return true;else return false;}var srcArr=[6,8,2];var resArr=srcArr.filter(callbackfn);assert(resArr.length>1);var desc=Object.getOwnPropertyDescriptor(resArr,1);assert.sameValue(desc.value,2);assert.sameValue(desc.writable,true);assert.sameValue(desc.enumerable,true);assert.sameValue(desc.configurable,true);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayCreated.filtered

theorem bad_flag : sample "function callbackfn(val,idx,obj){if(val%3)return true;else return false;}var srcArr=[6,8,2];var resArr=srcArr.filter(callbackfn);assert(resArr.length>1);var desc=Object.getOwnPropertyDescriptor(resArr,1);assert.sameValue(desc.value,2);assert.sameValue(desc.writable,false);assert.sameValue(desc.enumerable,true);assert.sameValue(desc.configurable,true);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCreated.bad_flag

theorem bad_form : sample "function callbackfn(val,idx,obj){if(val%3)return(4*val+2);else return(val/=3);}var srcArr=[1,6];var resArr=srcArr.map(callbackfn);assert(resArr.length>1);var desc=Object.getOwnPropertyDescriptor(resArr,1);assert.sameValue(desc.value,2);assert.sameValue(desc.writable,true);assert.sameValue(desc.enumerable,true);assert.sameValue(desc.configurable,true);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayCreated.bad_form

#print axioms JsProof.Objects.ArrayCallback.Output.stored
#print axioms JsProof.Objects.ArrayCallback.Output.mapped_slot
#print axioms JsProof.Objects.ArrayCallback.Output.filtered_slot
#print axioms JsProof.Objects.ArrayCallback.Output.rejected_slot
#print axioms JsProof.Objects.ArrayCallback.Output.callback_value
#print axioms JsProof.Objects.ArrayCallback.Output.per_map
#print axioms JsProof.Objects.ArrayCallback.Output.per_filter
end JsProof.Test262.ArrayCreated
