import Test262TypedCallbackCount
import Test262Reflexivity

/-!
Constant callback histories and count controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackCount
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
open TypedCallback.Read (family named finish raises simple same method ret close binding increment)
open TypedArrayFamily (address shared parentNode holderNode)
open Assign (lengthKey)
open TypedCallbackLength (Installation Shadow)
open TypedCallback (FamilyZero sinkId)
open TypedArrays.Callback (Traversal)
open TypedArrays.Callback.Count (Job)

set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedCallbackCount.lexAll
#print axioms JsProof.Test262.TypedCallbackCount.parse
#print axioms JsProof.Test262.TypedCallbackCount.verify
#print axioms JsProof.Test262.TypedCallbackCount.length
#print axioms JsProof.Test262.TypedCallbackCount.exact
#print axioms JsProof.Test262.TypedCallbackCount.offset
#print axioms JsProof.Test262.TypedCallbackCount.expanded
#print axioms JsProof.Test262.TypedCallbackCount.physical
#print axioms JsProof.Test262.TypedCallbackCount.seen
#print axioms JsProof.Test262.TypedCallbackCount.completed
#print axioms JsProof.Test262.TypedCallbackCount.sound
#print axioms JsProof.Test262.TypedCallbackCount.passBoth
#print axioms JsProof.Objects.TypedArrays.Callback.Count.index
#print axioms JsProof.Objects.TypedArrays.Callback.Count.recorded
#print axioms JsProof.Objects.TypedArrays.Callback.Count.step
#print axioms JsProof.Objects.TypedArrays.Callback.Count.range
#print axioms JsProof.Objects.TypedArrays.Callback.Count.all
#print axioms JsProof.Objects.TypedArrays.Callback.Count.length
#print axioms JsProof.Objects.TypedArrays.Callback.Count.position

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem mapHistory : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample1=new TA(makeCtorArg(98));var loop=0;Object.defineProperty(sample1,\"length\",{value:9});sample1.map(function(){loop++;return 0n;});assert.sameValue(loop,98);loop=0;var sample2=new TA(makeCtorArg(2));Object.defineProperty(sample2,\"length\",{get:function(){throw new Test262Error(\"no\");}});sample2.map(function(){loop++;return 0n;});assert.sameValue(loop,2);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackCount.mapHistory

theorem iterationHistory : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample1=new TA(makeCtorArg(81));var loop=0;Object.defineProperty(sample1,\"length\",{value:9});sample1.forEach(function(){loop++;});assert.sameValue(loop,81);var sample2=new TA(makeCtorArg(0));loop=0;Object.defineProperty(sample2,\"length\",{get:function(){throw new Test262Error(\"no\");}});sample2.forEach(function(){loop++;});assert.sameValue(loop,0);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackCount.iterationHistory

theorem wrongLength : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample1=new TA(makeCtorArg(98));var loop=0;Object.defineProperty(sample1,\"length\",{value:9});sample1.map(function(){loop++;return 0n;});assert.sameValue(loop,9);loop=0;var sample2=new TA(makeCtorArg(2));Object.defineProperty(sample2,\"length\",{get:function(){throw new Test262Error(\"no\");}});sample2.map(function(){loop++;return 0n;});assert.sameValue(loop,2);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackCount.wrongLength

theorem wrongMap : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample1=new TA(makeCtorArg(98));var loop=0;Object.defineProperty(sample1,\"length\",{value:9});sample1.map(function(){loop++;return 0;});assert.sameValue(loop,98);loop=0;var sample2=new TA(makeCtorArg(2));Object.defineProperty(sample2,\"length\",{get:function(){throw new Test262Error(\"no\");}});sample2.map(function(){loop++;return 0n;});assert.sameValue(loop,2);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackCount.wrongMap

theorem wrongReceiver : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample1=new TA(makeCtorArg(81));var loop=0;Object.defineProperty(sample1,\"length\",{value:9});sample2.forEach(function(){loop++;});assert.sameValue(loop,81);var sample2=new TA(makeCtorArg(0));loop=0;Object.defineProperty(sample2,\"length\",{get:function(){throw new Test262Error(\"no\");}});sample2.forEach(function(){loop++;});assert.sameValue(loop,0);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackCount.wrongReceiver
end JsProof.Test262.TypedCallbackCount
