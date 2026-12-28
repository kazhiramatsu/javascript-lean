import Test262IteratorAttemptStage
import Test262Reflexivity

/-!
Synthetic controls for indexed map holes, independent resize results
and the resource-sensitive counterexample. A favorable run alone
cannot establish the universal schedule requirement.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorAttempt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 5300000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorAttempt.Staged.read
#print axioms JsProof.Test262.IteratorAttempt.Staged.assemble
#print axioms JsProof.Test262.IteratorAttempt.lexAll
#print axioms JsProof.Test262.IteratorAttempt.parse
#print axioms JsProof.Test262.IteratorAttempt.Program.both
#print axioms JsProof.Test262.IteratorAttempt.Frame.fresh
#print axioms JsProof.Test262.IteratorAttempt.count_tracking
#print axioms JsProof.Test262.IteratorAttempt.Frame.prepared
#print axioms JsProof.Test262.IteratorAttempt.traverses
#print axioms JsProof.Test262.IteratorAttempt.clear
#print axioms JsProof.Test262.IteratorAttempt.physical
#print axioms JsProof.Test262.IteratorAttempt.Physical.caught
#print axioms JsProof.Test262.IteratorAttempt.Physical.changed
#print axioms JsProof.Test262.IteratorAttempt.Clear.length
#print axioms JsProof.Test262.IteratorAttempt.Clear.loaded
#print axioms JsProof.Test262.IteratorAttempt.Physical.stage
#print axioms JsProof.Test262.IteratorAttempt.unchanged_cell
#print axioms JsProof.Test262.IteratorAttempt.Physical.read
#print axioms JsProof.Test262.IteratorAttempt.Physical.probe
#print axioms JsProof.Test262.IteratorAttempt.invoked
#print axioms JsProof.Test262.IteratorAttempt.stored
#print axioms JsProof.Test262.IteratorAttempt.replied
#print axioms JsProof.Test262.IteratorAttempt.slot_update
#print axioms JsProof.Test262.IteratorAttempt.tick_update
#print axioms JsProof.Test262.IteratorAttempt.logTrace
#print axioms JsProof.Test262.IteratorAttempt.chronological
#print axioms JsProof.Test262.IteratorAttempt.Physical.event
#print axioms JsProof.Test262.IteratorAttempt.history
#print axioms JsProof.Test262.IteratorAttempt.prior
#print axioms JsProof.Test262.IteratorAttempt.Physical.callback
#print axioms JsProof.Test262.IteratorAttempt.columns_iff
#print axioms JsProof.Test262.IteratorAttempt.slots_iff
#print axioms JsProof.Test262.IteratorAttempt.matches_iff
#print axioms JsProof.Test262.IteratorAttempt.verified_iff
#print axioms JsProof.Test262.IteratorAttempt.Verified.unique
#print axioms JsProof.Test262.IteratorAttempt.Verified.invocation
#print axioms JsProof.Test262.IteratorAttempt.schedule_iff
#print axioms JsProof.Test262.IteratorAttempt.installed
#print axioms JsProof.Test262.IteratorAttempt.ready_iff
#print axioms JsProof.Test262.IteratorAttempt.Ready.size
#print axioms JsProof.Test262.IteratorAttempt.exact_iff
#print axioms JsProof.Test262.IteratorAttempt.all_iff
#print axioms JsProof.Test262.IteratorAttempt.checked
#print axioms JsProof.Test262.IteratorAttempt.numeric
#print axioms JsProof.Test262.IteratorAttempt.check_iff
#print axioms JsProof.Test262.IteratorAttempt.Success.unique
#print axioms JsProof.Test262.IteratorAttempt.passBoth
#print axioms JsProof.Test262.IteratorAttempt.Staged.passBoth

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem sparseResult : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize,'function');testWithTypedArrayConstructors(function(TA){var BPE=TA.BYTES_PER_ELEMENT;var buffer=new ArrayBuffer(BPE*3,{maxByteLength:BPE*5});var sample=new TA(buffer);var finalResult,expectedElements,expectedIndices,expectedArrays;var elements,indices,arrays,result;\nelements=[];indices=[];arrays=[];result=Array.prototype.map.call(sample,function(element,index,array){if(elements.length===0){try{buffer.resize(2*BPE);finalResult=undefined;expectedElements=[0,0];expectedIndices=[0,1];expectedArrays=[sample,sample];}catch(_){finalResult=2;expectedElements=[0,0,0];expectedIndices=[0,1,2];expectedArrays=[sample,sample,sample];}}elements.push(element);indices.push(index);arrays.push(array);return index;});\nassert.compareArray(elements,expectedElements,'log');assert.compareArray(indices,expectedIndices,'log');assert.compareArray(arrays,expectedArrays,'log');assert.compareArray(result,[0,1,finalResult],'value');\nelements=[];indices=[];arrays=[];result=Array.prototype.map.call(sample,function(element,index,array){if(elements.length===0){try{buffer.resize(5*BPE);}catch(_){}}elements.push(element);indices.push(index);arrays.push(array);return index;});\nassert.compareArray(elements,expectedElements,'log');assert.compareArray(indices,expectedIndices,'log');assert.compareArray(arrays,expectedArrays,'log');assert.compareArray(result,expectedIndices,'value');\n},null,['passthrough']);\n" = true := by kernel_rfl

def names := ["expectedElements","expectedIndices","expectedArrays"]
def d (i : Nat) : Leaf := .scalar (.number (.ofNat i))
def receiver : Leaf := .receiver
def bound (short : Bool) : Assignments :=
  if short then
    ⟨none,[("expectedElements",[d 0]),("expectedIndices",[d 0]),("expectedArrays",[receiver])]⟩
  else
    ⟨none,[("expectedElements",[d 0,d 0,d 0]),("expectedIndices",[d 0,d 1,d 2]),
      ("expectedArrays",[receiver,receiver,receiver])]⟩

def check : Assertions := ⟨names.map Vector.variableRef,.literal (.flag true)⟩
def small (wrongCatch : Bool) : Program :=
  ⟨⟨none,5,.basic none⟩,
    ⟨⟨.every,1,some (bound true),some (bound wrongCatch),.back (.flag true),none⟩,check⟩,
    ⟨⟨.every,5,none,none,.back (.flag true),none⟩,check⟩⟩

theorem allChoices : (small false).both = true := by kernel_rfl
theorem favorablePath : (small true).exact true true = true := by kernel_rfl
theorem catchRefutes : (small true).exact false true = false := by kernel_rfl

theorem refused (h : Passed (small true)) : False := by
  have accepted := exact_iff.mpr (h.coverage false true)
  rw [catchRefutes] at accepted
  cases accepted

theorem loose : (Staged.read (.basic none) "elements=[];indices=[];arrays=[];result=Array.prototype.every.call(sample,function(element,index,array){if(elements.length==0){try{buffer.resize(5*BPE);}catch(_){}}elements.push(element);indices.push(index);arrays.push(array);return true;});").isSome =
    false := by kernel_rfl
theorem columnMix : (Staged.read (.basic none) "elements=[];indices=[];arrays=[];result=Array.prototype.every.call(sample,function(element,index,array){if(elements.length===0){try{buffer.resize(5*BPE);}catch(_){}}elements.push(element);indices.push(index);arrays.push(index);return true;});").isSome =
    false := by kernel_rfl
theorem invalidType : ({small false with setup:=⟨some [],5,.basic none⟩} : Program).ready =
    false := by kernel_rfl
theorem otherFactory : (Staged.read (.basic none) "},null,['array']);").isSome = false :=
  by kernel_rfl
theorem incomplete : Staged.assemble [.endCall] = none := by kernel_rfl

#print axioms JsProof.Test262.IteratorAttempt.sparseResult
#print axioms JsProof.Test262.IteratorAttempt.allChoices
#print axioms JsProof.Test262.IteratorAttempt.refused
end JsProof.Test262.IteratorAttempt
