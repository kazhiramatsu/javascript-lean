import Test262TypedCallbackChange
import Test262Reflexivity

/-!
Interleaved re-reads and writes, strictness, early termination and negative controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackChange
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedArrayUpdate (Image Mirrors Frame image)
open TypedArrayWrite (Layout State fromView fromHeap)
open TypedCallback (Target Inherited Species sinkId)
open TypedArrays.Callback (Traversal)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedCallbackChange.lexAll
#print axioms JsProof.Test262.TypedCallbackChange.parse
#print axioms JsProof.Test262.TypedCallbackChange.verify
#print axioms JsProof.Test262.TypedCallbackChange.fetched
#print axioms JsProof.Test262.TypedCallbackChange.moved
#print axioms JsProof.Test262.TypedCallbackChange.traced
#print axioms JsProof.Test262.TypedCallbackChange.replay_append
#print axioms JsProof.Test262.TypedCallbackChange.bound
#print axioms JsProof.Test262.TypedCallbackChange.valid
#print axioms JsProof.Test262.TypedCallbackChange.fresh
#print axioms JsProof.Test262.TypedCallbackChange.physical
#print axioms JsProof.Test262.TypedCallbackChange.selected_mem
#print axioms JsProof.Test262.TypedCallbackChange.ordered
#print axioms JsProof.Test262.TypedCallbackChange.ran
#print axioms JsProof.Test262.TypedCallbackChange.sound
#print axioms JsProof.Test262.TypedCallbackChange.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem forward : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9,4,6]));sample.map(function(v,i){if(i<sample.length-1){sample[i+1]=9;}assert.sameValue(v,9);return 2;});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackChange.forward

theorem back : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2,5]));sample.reduceRight(function(a,v,i){if(i>0){sample[i-1]=5;}assert.sameValue(v,5);},0);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackChange.back

theorem writes : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9n,4n,6n]));var newVal=0n;sample.reduceRight(function(acc,val,i){if(i<sample.length-1){assert.sameValue(sample[i+1],newVal-1n);assert.sameValue(Reflect.set(sample,2,5n),true);}assert.sameValue(Reflect.set(sample,i,newVal),true);newVal++;},0n);assert.sameValue(sample[0],2n);assert.sameValue(sample[1],1n);assert.sameValue(sample[2],5n);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackChange.writes

theorem wrongNext : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9,4,6]));sample.map(function(v,i){if(i<sample.length-1){sample[i+1]=10;}assert.sameValue(v,9);return 2;});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackChange.wrongNext

theorem wrongPrev : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9n,4n,6n]));var newVal=0n;sample.reduceRight(function(acc,val,i){if(i<sample.length-1){assert.sameValue(sample[i+1],newVal-1n);assert.sameValue(Reflect.set(sample,2,7n),true);}assert.sameValue(Reflect.set(sample,i,newVal),true);newVal++;},0n);assert.sameValue(sample[0],2n);assert.sameValue(sample[1],1n);assert.sameValue(sample[2],5n);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackChange.wrongPrev

theorem mixed : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2,5]));sample.reduceRight(function(a,v,i){if(i>0){sample[i-1]=5n;}assert.sameValue(v,5);},0);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackChange.mixed

theorem eatEarly : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9,4,6]));sample.some(function(v,i){if(i<sample.length-1){sample[i+1]=10;}assert.sameValue(v,9);return 2;});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackChange.eatEarly

theorem implicitBad : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9,4,6]));sample.map(function(v,i){if(i<sample.length-1){sample[i+1]=9;}assert.sameValue(v,9);return\n2;});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackChange.implicitBad

theorem postfixAsi : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9n,4n,6n]));var newVal=0n;sample.reduceRight(function(acc,val,i){if(i<sample.length-1){assert.sameValue(sample[i+1],newVal-1n);assert.sameValue(Reflect.set(sample,2,5n),true);}assert.sameValue(Reflect.set(sample,i,newVal),true);newVal\n++;},0n);assert.sameValue(sample[0],2n);assert.sameValue(sample[1],1n);assert.sameValue(sample[2],5n);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackChange.postfixAsi

theorem other : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9,4,6]));sample.map(function(v,i){if(i<sample.length-1){sample[i+2]=9;}assert.sameValue(v,9);return 2;});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackChange.other

theorem noSeed : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2,5]));sample.reduceRight(function(a,v,i){if(i>0){sample[i-1]=5;}assert.sameValue(v,5);});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackChange.noSeed
end JsProof.Test262.TypedCallbackChange
