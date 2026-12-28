import Test262ArrayEffects
import Test262Reflexivity

/-!
Synthetic scripts for mutation, captured length, formal shadowing,
non-index properties, short-circuiting and argument order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEffects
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
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayEffects.lexAll
#print axioms JsProof.Test262.ArrayEffects.parse
#print axioms JsProof.Test262.ArrayEffects.verify
#print axioms JsProof.Test262.ArrayEffects.Read.no_split_increment
#print axioms JsProof.Test262.ArrayEffects.at_least_one
#print axioms JsProof.Test262.ArrayEffects.prepared
#print axioms JsProof.Test262.ArrayEffects.other_exact
#print axioms JsProof.Test262.ArrayEffects.Extra.excluded
#print axioms JsProof.Test262.ArrayEffects.no_alias
#print axioms JsProof.Test262.ArrayEffects.constructed
#print axioms JsProof.Test262.ArrayEffects.starts
#print axioms JsProof.Test262.ArrayEffects.global_get
#print axioms JsProof.Test262.ArrayEffects.computed
#print axioms JsProof.Test262.ArrayEffects.shortCircuit
#print axioms JsProof.Test262.ArrayEffects.alias_global
#print axioms JsProof.Test262.ArrayEffects.shadows
#print axioms JsProof.Test262.ArrayEffects.acted
#print axioms JsProof.Test262.ArrayEffects.next_probe
#print axioms JsProof.Test262.ArrayEffects.did
#print axioms JsProof.Test262.ArrayEffects.effects
#print axioms JsProof.Test262.ArrayEffects.invoked
#print axioms JsProof.Test262.ArrayEffects.via_species
#print axioms JsProof.Test262.ArrayEffects.event_body
#print axioms JsProof.Test262.ArrayEffects.observed_iff
#print axioms JsProof.Test262.ArrayEffects.asserted
#print axioms JsProof.Test262.ArrayEffects.run_iff
#print axioms JsProof.Test262.ArrayEffects.complete_effects
#print axioms JsProof.Test262.ArrayEffects.verify_iff
#print axioms JsProof.Test262.ArrayEffects.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem sparseExtra : sample "var called=0;function callbackfn(val,idx,obj){called++;return val!==4;}var obj={1:3,non_index_property:4,7:5,length:8};assert(Array.prototype.every.call(obj,callbackfn));assert.sameValue(called,2);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.sparseExtra

theorem duplicateKey : sample "var called=0;function callbackfn(val,idx,obj){called++;return val!==4;}var obj={1:3,non_index_property:4,1:5,length:8};assert(Array.prototype.every.call(obj,callbackfn));assert.sameValue(called,2);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.duplicateKey

theorem wrongCallCount : sample "var called=0;function callbackfn(val,idx,obj){called++;return val!==4;}var obj={1:3,non_index_property:4,7:5,length:8};assert(Array.prototype.every.call(obj,callbackfn));assert.sameValue(called,3);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.wrongCallCount

theorem namedKeys : sample "var callCnt=0;function callbackfn(val,idx,obj){callCnt++;}var srcArr=[1,,3];srcArr[\"i\"]=10;srcArr[true]=12;var resArr=srcArr.map(callbackfn);assert.sameValue(callCnt,2);assert.sameValue(resArr.length,3);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.namedKeys

theorem notUnbounded : sample "var callCnt=0;function callbackfn(val,idx,obj){callCnt\n++;}var srcArr=[1,,3];srcArr[\"i\"]=10;srcArr[true]=12;var resArr=srcArr.map(callbackfn);assert.sameValue(callCnt,2);assert.sameValue(resArr.length,3);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.notUnbounded

theorem writeNext : sample "var obj={0:8,1:7,length:2};function callbackfn(val,idx,o){if(idx===0){obj[idx+1]=14;}return val>9;}var testResult=Array.prototype.map.call(obj,callbackfn);assert.sameValue(testResult[1],true);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.writeNext

theorem staleItem : sample "var obj={0:8,1:7,length:2};function callbackfn(val,idx,o){if(idx===0){obj[idx+1]=14;}return val>9;}var testResult=Array.prototype.map.call(obj,callbackfn);assert.sameValue(testResult[1],false);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.staleItem

theorem writePrevious : sample "var result=false;function callbackfn(prevVal,curVal,idx,obj){if(idx===1){obj[idx-1]=53;}if(idx===0){result=(curVal===53);}}var obj={0:8,1:10,length:2};Array.prototype.reduceRight.call(obj,callbackfn,1);assert(result);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.writePrevious

theorem wrongDirection : sample "var result=false;function callbackfn(prevVal,curVal,idx,obj){if(idx===1){obj[idx+1]=53;}if(idx===0){result=(curVal===53);}}var obj={0:8,1:10,length:2};Array.prototype.reduceRight.call(obj,callbackfn,1);assert(result);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.wrongDirection

theorem combined : sample "var testResult=false;function callbackfn(prevVal,curVal,idx,obj){if(prevVal===9||curVal===9){testResult=true;}}var obj={0:8,non_index_property:9,5:20,length:8};Array.prototype.reduceRight.call(obj,callbackfn,\"start\");assert.sameValue(testResult,false);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.combined

theorem newEntry : sample "var testResult=false;function callbackfn(prevVal,curVal,idx,obj){if(prevVal===9||curVal===9){testResult=true;}}var obj={0:8,non_index_property:9,5:9,length:8};Array.prototype.reduceRight.call(obj,callbackfn,\"start\");assert.sameValue(testResult,false);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.newEntry

theorem selected : sample "var accessed=false;function callbackfn(val,idx,obj){accessed=true;return val===2;}var obj={1:3,non_index_property:4,2:2,length:4};var newArr=Array.prototype.filter.call(obj,callbackfn);assert.sameValue(newArr.length,1);assert.sameValue(newArr[0],2);assert(accessed);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.selected

theorem incorrectMember : sample "var accessed=false;function callbackfn(val,idx,obj){accessed=true;return val===2;}var obj={1:3,non_index_property:4,2:2,length:4};var newArr=Array.prototype.filter.call(obj,callbackfn);assert.sameValue(newArr.length,1);assert.sameValue(newArr[0],3);assert(accessed);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.incorrectMember

theorem unseeded : sample "var callCnt=0;function callbackfn(prevVal,curVal,idx,obj){callCnt++;return curVal;}var srcArr=['A','B','C'];srcArr[\"i\"]=99;srcArr[true]=80;srcArr.reduce(callbackfn);assert.sameValue(callCnt,2);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.unseeded

theorem shortWitness : sample "function callbackfn(val,idx,obj){if(idx===0){obj[idx+1]=16;}return val>8;}var obj={0:2,1:4,length:2};assert(Array.prototype.some.call(obj,callbackfn));" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.shortWitness

theorem undeclared : sample "function callbackfn(val,idx,obj){if(idx===0){obj[idx+1]=16;}return result>8;}var obj={0:2,1:4,length:2};assert(Array.prototype.some.call(obj,callbackfn));" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.undeclared

theorem noClaim : sample "var callCnt=0;function callbackfn(prevVal,curVal,idx,obj){callCnt++;return curVal;}var srcArr=['A','B','C'];srcArr[\"i\"]=99;srcArr[true]=80;srcArr.reduce(callbackfn);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.noClaim

theorem readAll : sample "function callbackfn(val,idx,obj){if(idx===0){obj[idx+1]=16;}return val>8;}var obj={0:2,1:4,length:2};assert(Array.prototype.some.call(obj,callbackfn));assert(false);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayEffects.readAll

#print axioms JsProof.Objects.ArrayCallback.VisitWrite.found
#print axioms JsProof.Objects.ArrayCallback.VisitWrite.replace
#print axioms JsProof.Objects.ArrayCallback.VisitWrite.preserved
#print axioms JsProof.Objects.ArrayCallback.VisitWrite.stored
#print axioms JsProof.Objects.ArrayCallback.VisitWrite.subsequent
#print axioms JsProof.Objects.ArrayCallback.VisitWrite.event_slot
end JsProof.Test262.ArrayEffects
