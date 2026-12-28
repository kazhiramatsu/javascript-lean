import Test262TypedRABAttemptStage
import Test262Reflexivity

/-!
Two independently caught failures and joint classifier coverage.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat)
open IteratorAttempt (Frame Call Attempt Answer Check Leaf Vector Assertions)
open TypedArrayFamily (Family Features)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedRABAttempt.lexAll
#print axioms JsProof.Test262.TypedRABAttempt.parse
#print axioms JsProof.Test262.TypedRABAttempt.verify
#print axioms JsProof.Test262.TypedRABAttempt.recorded
#print axioms JsProof.Test262.TypedRABAttempt.invoked
#print axioms JsProof.Test262.TypedRABAttempt.transition
#print axioms JsProof.Test262.TypedRABAttempt.checked
#print axioms JsProof.Test262.TypedRABAttempt.read_slot
#print axioms JsProof.Test262.TypedRABAttempt.visited
#print axioms JsProof.Test262.TypedRABAttempt.helper
#print axioms JsProof.Test262.TypedRABAttempt.missing
#print axioms JsProof.Test262.TypedRABAttempt.tiny
#print axioms JsProof.Test262.TypedRABAttempt.encoded
#print axioms JsProof.Test262.TypedRABAttempt.exact_list
#print axioms JsProof.Test262.TypedRABAttempt.each
#print axioms JsProof.Test262.TypedRABAttempt.bytes
#print axioms JsProof.Test262.TypedRABAttempt.check_result_iff
#print axioms JsProof.Test262.TypedRABAttempt.evaluate_iff
#print axioms JsProof.Test262.TypedRABAttempt.Verified.unique
#print axioms JsProof.Test262.TypedRABAttempt.schedule_iff
#print axioms JsProof.Test262.TypedRABAttempt.Success.unique
#print axioms JsProof.Test262.TypedRABAttempt.concrete_run
#print axioms JsProof.Test262.TypedRABAttempt.scenario
#print axioms JsProof.Test262.TypedRABAttempt.sink_preserves
#print axioms JsProof.Test262.TypedRABAttempt.answer_preserves
#print axioms JsProof.Test262.TypedRABAttempt.present
#print axioms JsProof.Test262.TypedRABAttempt.trace
#print axioms JsProof.Test262.TypedRABAttempt.count
#print axioms JsProof.Test262.TypedRABAttempt.all_present
#print axioms JsProof.Test262.TypedRABAttempt.invoked_all
#print axioms JsProof.Test262.TypedRABAttempt.exact_iff
#print axioms JsProof.Test262.TypedRABAttempt.all_iff
#print axioms JsProof.Test262.TypedRABAttempt.combined
#print axioms JsProof.Test262.TypedRABAttempt.Scenario.all_calls
#print axioms JsProof.Test262.TypedRABAttempt.check_iff
#print axioms JsProof.Test262.TypedRABAttempt.passBoth
#print axioms JsProof.Test262.TypedRABAttempt.Staged.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem joint : sample "testWithTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var NaNvalue=isFloatTypedArrayConstructor(TA)?NaN:0;var buffer=new ArrayBuffer(BPE*3,{maxByteLength:BPE*5});var sample=new TA(buffer);var finalElement,finalResult,expectedElements,expectedIndices,expectedArrays;var elements,indices,arrays,result;\nelements=[];indices=[];arrays=[];result=sample.filter(function(element,index,array){if(elements.length===0){try{buffer.resize(BPE);finalElement=undefined;finalResult=NaNvalue;expectedElements=[0];expectedIndices=[0];expectedArrays=[sample];}catch(_){finalElement=0;finalResult=0;expectedElements=[0,0,0];expectedIndices=[0,1,2];expectedArrays=[sample,sample,sample];}}elements.push(element);indices.push(index);arrays.push(array);return true;});\nassert.compareArray(elements,[0,finalElement,finalElement],'c');assert.compareArray(indices,[0,1,2],'c');assert.compareArray(arrays,[sample,sample,sample],'c');assert.compareArray(result,[0,finalResult,finalResult],'r');\nelements=[];indices=[];arrays=[];result=sample.filter(function(element,index,array){if(elements.length===0){try{buffer.resize(5*BPE);}catch(_){}}elements.push(element);indices.push(index);arrays.push(array);return true;});\nassert.compareArray(elements,expectedElements,'c');assert.compareArray(indices,expectedIndices,'c');assert.compareArray(arrays,expectedArrays,'c');assert.compareArray(result,expectedElements,'r');\n},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRABAttempt.joint

theorem wrongInteger : sample "testWithTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var NaNvalue=isFloatTypedArrayConstructor(TA)?NaN:0;var buffer=new ArrayBuffer(BPE*3,{maxByteLength:BPE*5});var sample=new TA(buffer);var finalElement,finalResult,expectedElements,expectedIndices,expectedArrays;var elements,indices,arrays,result;\nelements=[];indices=[];arrays=[];result=sample.filter(function(element,index,array){if(elements.length===0){try{buffer.resize(BPE);finalElement=undefined;finalResult=0;expectedElements=[0];expectedIndices=[0];expectedArrays=[sample];}catch(_){finalElement=0;finalResult=0;expectedElements=[0,0,0];expectedIndices=[0,1,2];expectedArrays=[sample,sample,sample];}}elements.push(element);indices.push(index);arrays.push(array);return true;});\nassert.compareArray(elements,[0,finalElement,finalElement],'c');assert.compareArray(indices,[0,1,2],'c');assert.compareArray(arrays,[sample,sample,sample],'c');assert.compareArray(result,[0,finalResult,finalResult],'r');\nelements=[];indices=[];arrays=[];result=sample.filter(function(element,index,array){if(elements.length===0){try{buffer.resize(5*BPE);}catch(_){}}elements.push(element);indices.push(index);arrays.push(array);return true;});\nassert.compareArray(elements,expectedElements,'c');assert.compareArray(indices,expectedIndices,'c');assert.compareArray(arrays,expectedArrays,'c');assert.compareArray(result,expectedElements,'r');\n},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRABAttempt.wrongInteger

theorem badCatch : sample "testWithTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var NaNvalue=isFloatTypedArrayConstructor(TA)?NaN:0;var buffer=new ArrayBuffer(BPE*3,{maxByteLength:BPE*5});var sample=new TA(buffer);var finalElement,expectedElements,expectedIndices,expectedArrays;var elements,indices,arrays,result;\nelements=[];indices=[];arrays=[];result=sample.map(function(element,index,array){if(elements.length===0){try{buffer.resize(BPE);finalElement=undefined;expectedElements=[0];expectedIndices=[0];expectedArrays=[sample];}catch(_){finalElement=0;expectedElements=[0,0,0];expectedIndices=[2,1,0];expectedArrays=[sample,sample,sample];}}elements.push(element);indices.push(index);arrays.push(array);return index;});\nassert.compareArray(elements,[0,finalElement,finalElement],'c');assert.compareArray(indices,[0,1,2],'c');assert.compareArray(arrays,[sample,sample,sample],'c');assert.compareArray(result,[0,1,2],'r');\nelements=[];indices=[];arrays=[];result=sample.map(function(element,index,array){if(elements.length===0){try{buffer.resize(5*BPE);}catch(_){}}elements.push(element);indices.push(index);arrays.push(array);return index;});\nassert.compareArray(elements,expectedElements,'c');assert.compareArray(indices,expectedIndices,'c');assert.compareArray(arrays,expectedArrays,'c');assert.compareArray(result,expectedIndices,'r');\n},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRABAttempt.badCatch

theorem foldReversed : sample "testWithTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var buffer=new ArrayBuffer(BPE*3,{maxByteLength:BPE*5});var sample=new TA(buffer);var secondNext,expectedPrevs,expectedNexts,expectedIndices,expectedArrays;var prevs,nexts,indices,arrays,result;\nprevs=[];nexts=[];indices=[];arrays=[];result=sample.reduceRight(function(prev,next,index,array){if(prevs.length===0){try{buffer.resize(BPE);secondNext=undefined;expectedPrevs=[9];expectedNexts=[0];expectedIndices=[0];expectedArrays=[sample];}catch(_){secondNext=0;expectedPrevs=[9,2,1];expectedNexts=[0,0,0];expectedIndices=[2,1,0];expectedArrays=[sample,sample,sample];}}prevs.push(prev);nexts.push(next);indices.push(index);arrays.push(array);return index;},9);\nassert.compareArray(prevs,[9,2,1],'c');assert.compareArray(nexts,[0,secondNext,0],'c');assert.compareArray(indices,[2,1,0],'c');assert.compareArray(arrays,[sample,sample,sample],'c');assert.sameValue(result,0,'r');\nprevs=[];nexts=[];indices=[];arrays=[];result=sample.reduceRight(function(prev,next,index,array){if(prevs.length===0){try{buffer.resize(5*BPE);}catch(_){}}prevs.push(prev);nexts.push(next);indices.push(index);arrays.push(array);return index;},9);\nassert.compareArray(prevs,expectedPrevs,'c');assert.compareArray(nexts,expectedNexts,'c');assert.compareArray(indices,expectedIndices,'c');assert.compareArray(arrays,expectedArrays,'c');assert.sameValue(result,expectedIndices[expectedIndices.length-1],'r');\n},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRABAttempt.foldReversed
end JsProof.Test262.TypedRABAttempt
