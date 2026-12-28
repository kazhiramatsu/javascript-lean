import Test262ArrayEdge
import Test262Reflexivity

/-!
Independent safe-integer properties, exception identity and effects.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEdge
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
open ArrayCallback (Event Executes)
open ArraySearch (limit)
open Compound.ArithmeticNumber (sum)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayEdge.lexAll
#print axioms JsProof.Test262.ArrayEdge.parse
#print axioms JsProof.Test262.ArrayEdge.verify
#print axioms JsProof.Test262.ArrayEdge.exact_offset
#print axioms JsProof.Test262.ArrayEdge.exact_advance
#print axioms JsProof.Test262.ArrayEdge.resolved_call
#print axioms JsProof.Test262.ArrayEdge.writes_iff
#print axioms JsProof.Test262.ArrayEdge.installed_block
#print axioms JsProof.Test262.ArrayEdge.refused
#print axioms JsProof.Test262.ArrayEdge.absence
#print axioms JsProof.Test262.ArrayEdge.assertions
#print axioms JsProof.Test262.ArrayEdge.executed_iff
#print axioms JsProof.Test262.ArrayEdge.edit_iff
#print axioms JsProof.Test262.ArrayEdge.push_commits
#print axioms JsProof.Test262.ArrayEdge.recorded
#print axioms JsProof.Test262.ArrayEdge.thrown_after_push
#print axioms JsProof.Test262.ArrayEdge.prepared
#print axioms JsProof.Test262.ArrayEdge.compare_values
#print axioms JsProof.Test262.ArrayEdge.observed_reads
#print axioms JsProof.Test262.ArrayEdge.last_call
#print axioms JsProof.Test262.ArrayEdge.fold_iff
#print axioms JsProof.Test262.ArrayEdge.accepted
#print axioms JsProof.Test262.ArrayEdge.verify_iff
#print axioms JsProof.Test262.ArrayEdge.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem moves : sample "var startIndex=Number.MAX_SAFE_INTEGER-5;var arrayLike={0:5,1:9,2:0,length:Number.MAX_SAFE_INTEGER,};arrayLike[startIndex]=-2;arrayLike[startIndex+2]=11;Array.prototype.copyWithin.call(arrayLike,0,startIndex,startIndex+3);assert.sameValue(arrayLike[0],-2);assert.sameValue(1 in arrayLike,false);assert.sameValue(arrayLike[2],11);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayEdge.moves

theorem refutes_present : sample "var startIndex=Number.MAX_SAFE_INTEGER-5;var arrayLike={0:5,1:9,2:0,length:Number.MAX_SAFE_INTEGER,};arrayLike[startIndex]=-2;arrayLike[startIndex+2]=11;Array.prototype.copyWithin.call(arrayLike,0,startIndex,startIndex+3);assert.sameValue(arrayLike[0],-2);assert.sameValue(1 in arrayLike,true);assert.sameValue(arrayLike[2],11);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEdge.refutes_present

theorem uses_identity : sample "var value={};var startIndex=Number.MAX_SAFE_INTEGER-5;var arrayLike={length:Number.MAX_SAFE_INTEGER,};Array.prototype.fill.call(arrayLike,value,startIndex,startIndex+3);assert.sameValue(arrayLike[startIndex+0],value);assert.sameValue(arrayLike[startIndex+1],value);assert.sameValue(arrayLike[startIndex+2],value);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayEdge.uses_identity

theorem out_of_bounds : sample "var value={};var startIndex=Number.MAX_SAFE_INTEGER-5;var arrayLike={length:Number.MAX_SAFE_INTEGER,};Array.prototype.fill.call(arrayLike,value,startIndex,startIndex+2);assert.sameValue(arrayLike[startIndex+0],value);assert.sameValue(arrayLike[startIndex+1],value);assert.sameValue(arrayLike[startIndex+2],value);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEdge.out_of_bounds

theorem partial_write : sample "var arrayLike={length:Number.MAX_SAFE_INTEGER-4,};Object.defineProperty(arrayLike,Number.MAX_SAFE_INTEGER-2,{value:44,writable:false,enumerable:true,configurable:false,});assert.throws(TypeError,function(){Array.prototype.push.call(arrayLike,13,15,17);});assert.sameValue(arrayLike[Number.MAX_SAFE_INTEGER-4],13);assert.sameValue(arrayLike[Number.MAX_SAFE_INTEGER-3],15);assert.sameValue(arrayLike[Number.MAX_SAFE_INTEGER-2],44);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayEdge.partial_write

theorem writable : sample "var arrayLike={length:Number.MAX_SAFE_INTEGER-4,};Object.defineProperty(arrayLike,Number.MAX_SAFE_INTEGER-2,{value:44,writable:true,enumerable:true,configurable:false,});assert.throws(TypeError,function(){Array.prototype.push.call(arrayLike,13,15,17);});assert.sameValue(arrayLike[Number.MAX_SAFE_INTEGER-4],13);assert.sameValue(arrayLike[Number.MAX_SAFE_INTEGER-3],15);assert.sameValue(arrayLike[Number.MAX_SAFE_INTEGER-2],44);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEdge.writable

theorem old_unchanged : sample "var arrayLike={length:Number.MAX_SAFE_INTEGER-4,};Object.defineProperty(arrayLike,Number.MAX_SAFE_INTEGER-2,{value:44,writable:false,enumerable:true,configurable:false,});assert.throws(TypeError,function(){Array.prototype.push.call(arrayLike,13,15,17);});assert.sameValue(arrayLike[Number.MAX_SAFE_INTEGER-4],13);assert.sameValue(arrayLike[Number.MAX_SAFE_INTEGER-3],17);assert.sameValue(arrayLike[Number.MAX_SAFE_INTEGER-2],44);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEdge.old_unchanged

theorem caught : sample "var arrayLike={length:Number.MAX_SAFE_INTEGER,};arrayLike[Number.MAX_SAFE_INTEGER-2]=8;arrayLike[Number.MAX_SAFE_INTEGER-5]=6;var accumulator=function(acc,el,index){acc.push([el,index]);if(el===6){throw acc;}return acc;};try{Array.prototype.reduceRight.call(arrayLike,accumulator,[]);throw new Test262Error(\"fallback\");}catch(acc){assert.sameValue(acc.length,2);assert.compareArray(acc[0],[8,Number.MAX_SAFE_INTEGER-2]);assert.compareArray(acc[1],[6,Number.MAX_SAFE_INTEGER-5]);}" true = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayEdge.caught

theorem wrong_index : sample "var arrayLike={length:Number.MAX_SAFE_INTEGER,};arrayLike[Number.MAX_SAFE_INTEGER-2]=8;arrayLike[Number.MAX_SAFE_INTEGER-5]=6;var accumulator=function(acc,el,index){acc.push([el,index]);if(el===6){throw acc;}return acc;};try{Array.prototype.reduceRight.call(arrayLike,accumulator,[]);throw new Test262Error(\"fallback\");}catch(acc){assert.sameValue(acc.length,2);assert.compareArray(acc[0],[8,Number.MAX_SAFE_INTEGER-2]);assert.compareArray(acc[1],[6,Number.MAX_SAFE_INTEGER-4]);}" true = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEdge.wrong_index

theorem throw_break : sample "var arrayLike={length:Number.MAX_SAFE_INTEGER,};arrayLike[Number.MAX_SAFE_INTEGER-2]=8;arrayLike[Number.MAX_SAFE_INTEGER-5]=6;var accumulator=function(acc,el,index){acc.push([el,index]);if(el===6){throw\nacc;}return acc;};try{Array.prototype.reduceRight.call(arrayLike,accumulator,[]);throw new Test262Error(\"fallback\");}catch(acc){assert.sameValue(acc.length,2);assert.compareArray(acc[0],[8,Number.MAX_SAFE_INTEGER-2]);assert.compareArray(acc[1],[6,Number.MAX_SAFE_INTEGER-5]);}" true = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEdge.throw_break

theorem wrong_helper : sample "var arrayLike={length:Number.MAX_SAFE_INTEGER,};arrayLike[Number.MAX_SAFE_INTEGER-2]=8;arrayLike[Number.MAX_SAFE_INTEGER-5]=6;var accumulator=function(acc,el,index){acc.push([el,index]);if(el===6){throw acc;}return acc;};try{Array.prototype.reduceRight.call(arrayLike,accumulator,[]);throw new Test262Error(\"fallback\");}catch(acc){assert.sameValue(acc.length,2);assert.compareArray(acc[0],[8,Number.MAX_SAFE_INTEGER-2]);assert.compareArray(acc[1],[6,Number.MAX_SAFE_INTEGER-5]);}" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEdge.wrong_helper

theorem no_throw : sample "var arrayLike={length:Number.MAX_SAFE_INTEGER,};arrayLike[Number.MAX_SAFE_INTEGER-2]=8;arrayLike[Number.MAX_SAFE_INTEGER-5]=6;var accumulator=function(acc,el,index){acc.push([el,index]);if(el===9){throw acc;}return acc;};try{Array.prototype.reduceRight.call(arrayLike,accumulator,[]);throw new Test262Error(\"fallback\");}catch(acc){assert.sameValue(acc.length,2);assert.compareArray(acc[0],[8,Number.MAX_SAFE_INTEGER-2]);assert.compareArray(acc[1],[6,Number.MAX_SAFE_INTEGER-5]);}" true = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEdge.no_throw

#print axioms JsProof.Objects.ArrayUpdate.committed_prefix

#print axioms JsProof.Objects.ArrayUpdate.push_prepared
#print axioms JsProof.Objects.ArrayUpdate.push_prefix
#print axioms JsProof.Objects.ArrayCallback.fold_never_throws
#print axioms JsProof.Objects.ArrayCallback.result_never_throws
#print axioms JsProof.Objects.ArrayCallback.tick_threw
#print axioms JsProof.Objects.ArrayCallback.Visits.thrown_last
end JsProof.Test262.ArrayEdge
