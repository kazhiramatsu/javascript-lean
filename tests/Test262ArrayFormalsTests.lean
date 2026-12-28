import Test262ArrayFormals
import Test262Reflexivity

/-!
Synthetic observations of the actual reduction window, both directions,
default parameters, extra indices and misbound initialization.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFormals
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
open Defaults (Formal arity)
open FunctionMetadata (FunctionValue)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayFormals.lexAll
#print axioms JsProof.Test262.ArrayFormals.parse
#print axioms JsProof.Test262.ArrayFormals.verify
#print axioms JsProof.Test262.ArrayFormals.function_length
#print axioms JsProof.Test262.ArrayFormals.function_name
#print axioms JsProof.Test262.ArrayFormals.initialized
#print axioms JsProof.Test262.ArrayFormals.length_read
#print axioms JsProof.Test262.ArrayFormals.plain_read
#print axioms JsProof.Test262.ArrayFormals.default_read
#print axioms JsProof.Test262.ArrayFormals.callback_sets
#print axioms JsProof.Test262.ArrayFormals.callback_skips
#print axioms JsProof.Test262.ArrayFormals.fold_plain
#print axioms JsProof.Test262.ArrayFormals.lookup
#print axioms JsProof.Test262.ArrayFormals.prepared
#print axioms JsProof.Test262.ArrayFormals.visits
#print axioms JsProof.Test262.ArrayFormals.below
#print axioms JsProof.Test262.ArrayFormals.no_extra_index
#print axioms JsProof.Test262.ArrayFormals.callback_args
#print axioms JsProof.Test262.ArrayFormals.default_bound
#print axioms JsProof.Test262.ArrayFormals.result_read
#print axioms JsProof.Test262.ArrayFormals.run_iff
#print axioms JsProof.Test262.ArrayFormals.verify_iff
#print axioms JsProof.Test262.ArrayFormals.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem forward : sample "var testResult=false;function callbackfn(prevVal,curVal,idx,obj){if(idx===1){testResult=(prevVal===7);}}var obj=function(x,y,z){return x+y+z;};obj[2]=8;obj[0]=7;obj[1]=3;obj[6]=9;Array.prototype.reduce.call(obj,callbackfn);assert(testResult);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFormals.forward

theorem reverse : sample "var testResult=false;function callbackfn(prevVal,curVal,idx,obj){if(idx===1){testResult=(prevVal===8);}}var obj=function(x,y,z){return x+y+z;};obj[2]=8;obj[0]=7;obj[1]=3;obj[6]=9;Array.prototype.reduceRight.call(obj,callbackfn);assert(testResult);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFormals.reverse

theorem unchanged : sample "var testResult=false;function callbackfn(prevVal,curVal,idx,obj){if(idx===1){testResult=(prevVal===8);}}var obj=function(x,y,z){return x+y+z;};obj[2]=8;obj[3]=20;obj[0]=7;obj[1]=3;obj[6]=9;Array.prototype.reduceRight.call(obj,callbackfn);assert(testResult);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFormals.unchanged

theorem default_cutoff : sample "var testResult=false;var initialValue=12;function callbackfn(prevVal,curVal,idx,obj){if(idx===1){testResult=(curVal===3);}}var obj=function(x,y,z=0){return x+y+z;};obj[2]=8;obj[0]=7;obj[1]=3;obj[6]=9;Array.prototype.reduceRight.call(obj,callbackfn,initialValue);assert(testResult);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFormals.default_cutoff

theorem too_early : sample "var testResult=false;var initialValue=12;function callbackfn(prevVal,curVal,idx,obj){if(idx===1){testResult=(curVal===3);}}var obj=function(x,y=0,z){return x+y+z;};obj[2]=8;obj[0]=7;obj[1]=3;obj[6]=9;Array.prototype.reduceRight.call(obj,callbackfn,initialValue);assert(testResult);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFormals.too_early

theorem not_an_array : sample "var testResult=false;var initialValue=12;function callbackfn(prevVal,curVal,idx,obj){if(idx===6){testResult=(curVal===9);}}var obj=function(x,y,z){return x+y+z;};obj[2]=8;obj[0]=7;obj[1]=3;obj[6]=9;Array.prototype.reduceRight.call(obj,callbackfn,initialValue);assert(testResult);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFormals.not_an_array

theorem no_default : sample "var testResult=false;function callbackfn(prevVal,curVal,idx,obj){if(idx===1){testResult=(prevVal===9);}}var obj=function(x,y,z){return x+y+z;};obj[2]=8;obj[0]=7;obj[1]=3;obj[6]=9;Array.prototype.reduceRight.call(obj,callbackfn);assert(testResult);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFormals.no_default

theorem no_extra : sample "var testResult=false;function callbackfn(prevVal,curVal,idx,obj){if(idx===1){testResult=(prevVal===8);}}var obj=function(x,x,z){return x+y+z;};obj[2]=8;obj[0]=7;obj[1]=3;obj[6]=9;Array.prototype.reduceRight.call(obj,callbackfn);assert(testResult);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFormals.no_extra

theorem unbound_value : sample "var testResult=false;var initialValue=12;function callbackfn(prevVal,curVal,idx,obj){if(idx===1){testResult=(curVal===3);}}var obj=function(x,y,z){return x+y+z;};obj[2]=8;obj[0]=7;obj[1]=3;obj[6]=9;Array.prototype.reduceRight.call(obj,callbackfn,testResult);assert(testResult);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFormals.unbound_value

#print axioms JsProof.Objects.OrdinaryIndex.put_iff
#print axioms JsProof.Objects.OrdinaryIndex.fill_iff
#print axioms JsProof.Objects.OrdinaryIndex.Stored.commit
#print axioms JsProof.Objects.OrdinaryIndex.Filled.preserves
end JsProof.Test262.ArrayFormals
