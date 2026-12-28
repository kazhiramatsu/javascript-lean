import Test262TypedCallbackPredicate
import Test262Reflexivity

/-!
Predicate mutation and the distinction between captured and final cells.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackPredicate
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

open TypedCallbackChange (Step Task Ran)
open TypedCallbackChange (Visit Factories selected selected_mem)
open TypedCallbackDetach (predicate)
open TypedCallbackDetach.Read (strictEqual)
open TypedCallbackChange.Read (ending)
open TypedCallback.Read (nat create)
open TypedCallback (Parts compatible)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedCallbackPredicate.lexAll
#print axioms JsProof.Test262.TypedCallbackPredicate.parse
#print axioms JsProof.Test262.TypedCallbackPredicate.verify
#print axioms JsProof.Test262.TypedCallbackPredicate.commands
#print axioms JsProof.Test262.TypedCallbackPredicate.common
#print axioms JsProof.Test262.TypedCallbackPredicate.sound
#print axioms JsProof.Test262.TypedCallbackPredicate.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem replaced : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var arr=[4,8];var sample;var result;sample=new TA(makeCtorArg(2));sample.find(function(val,i){sample[i]=arr[i];assert.sameValue(val,0);});assert(compareArray(sample,arr));sample=new TA(arr);result=sample.find(function(val,i){if(i===0){sample[1]=6;}return val===6;});assert.sameValue(result,6);sample=new TA(arr);result=sample.find(function(){sample[0]=5;return true;});assert.sameValue(result,4);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackPredicate.replaced

theorem past : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var arr=[6n,7n,8n];var sample;var result;sample=new TA(makeCtorArg(3));sample.findLastIndex(function(val,i){sample[i]=arr[i];assert.sameValue(val,0n);});assert(compareArray(sample,arr));sample=new TA(arr);result=sample.findLastIndex(function(val,i){if(i<2){sample[2]=3n;}return val===3n;});assert.sameValue(result,-1);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackPredicate.past

theorem reread : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var arr=[4,8];var sample;var result;sample=new TA(makeCtorArg(2));sample.find(function(val,i){sample[i]=arr[i];assert.sameValue(val,0);});assert(compareArray(sample,arr));sample=new TA(arr);result=sample.find(function(val,i){if(i===0){sample[1]=6;}return val===6;});assert.sameValue(result,6);sample=new TA(arr);result=sample.find(function(){sample[0]=5;return true;});assert.sameValue(result,5);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackPredicate.reread

theorem frozen : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var arr=[4,8];var sample;var result;sample=new TA(makeCtorArg(2));sample.find(function(val,i){sample[i]=arr[i];assert.sameValue(val,0);});assert(compareArray(sample,arr));sample=new TA(arr);result=sample.find(function(val,i){if(i===0){sample[1]=6;}return val===6;});assert.sameValue(result,undefined);sample=new TA(arr);result=sample.find(function(){sample[0]=5;return true;});assert.sameValue(result,4);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackPredicate.frozen

theorem badLength : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var arr=[6n,7n,8n];var sample;var result;sample=new TA(makeCtorArg(2));sample.findLastIndex(function(val,i){sample[i]=arr[i];assert.sameValue(val,0n);});assert(compareArray(sample,arr));sample=new TA(arr);result=sample.findLastIndex(function(val,i){if(i<2){sample[2]=3n;}return val===3n;});assert.sameValue(result,-1);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackPredicate.badLength

theorem earlyChange : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var arr=[6n,7n,8n];var sample;var result;sample=new TA(makeCtorArg(3));sample.findLastIndex(function(val,i){sample[i]=arr[i];assert.sameValue(val,0n);});assert(compareArray(sample,arr));sample=new TA(arr);result=sample.findLastIndex(function(val,i){if(i===2){sample[0]=3n;}return val===3n;});assert.sameValue(result,-1);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackPredicate.earlyChange

theorem strictToken : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var arr=[4,8];var sample;var result;sample=new TA(makeCtorArg(2));sample.find(function(val,i){sample[i]=arr[i];assert.sameValue(val,0);});assert(compareArray(sample,arr));sample=new TA(arr);result=sample.find(function(val,i){if(i==0){sample[1]=6;}return val===6;});assert.sameValue(result,6);sample=new TA(arr);result=sample.find(function(){sample[0]=5;return true;});assert.sameValue(result,4);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackPredicate.strictToken

theorem mixedKind : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var arr=[6n,7n,8n];var sample;var result;sample=new TA(makeCtorArg(3));sample.findLastIndex(function(val,i){sample[i]=arr[i];assert.sameValue(val,0n);});assert(compareArray(sample,arr));sample=new TA(arr);result=sample.findLastIndex(function(val,i){if(i<2){sample[2]=3;}return val===3n;});assert.sameValue(result,-1);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackPredicate.mixedKind

theorem wrongArray : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var arr=[\"4\",8];var sample;var result;sample=new TA(makeCtorArg(2));sample.find(function(val,i){sample[i]=arr[i];assert.sameValue(val,0);});assert(compareArray(sample,arr));sample=new TA(arr);result=sample.find(function(val,i){if(i===0){sample[1]=6;}return val===6;});assert.sameValue(result,6);sample=new TA(arr);result=sample.find(function(){sample[0]=5;return true;});assert.sameValue(result,4);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackPredicate.wrongArray
end JsProof.Test262.TypedCallbackPredicate
