import Test262TypedCallbackLength
import Test262Reflexivity

/-!
Length descriptor, getter and factory controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackLength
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

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedCallbackLength.lexAll
#print axioms JsProof.Test262.TypedCallbackLength.parse
#print axioms JsProof.Test262.TypedCallbackLength.verify
#print axioms JsProof.Test262.TypedCallbackLength.valid
#print axioms JsProof.Test262.TypedCallbackLength.ordinary
#print axioms JsProof.Test262.TypedCallbackLength.defined
#print axioms JsProof.Test262.TypedCallbackLength.read_control
#print axioms JsProof.Test262.TypedCallbackLength.chain
#print axioms JsProof.Test262.TypedCallbackLength.different
#print axioms JsProof.Test262.TypedCallbackLength.preserves
#print axioms JsProof.Test262.TypedCallbackLength.installation
#print axioms JsProof.Test262.TypedCallbackLength.untouched
#print axioms JsProof.Test262.TypedCallbackLength.sound
#print axioms JsProof.Test262.TypedCallbackLength.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem counted : sample "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9,13,21]));var calls=0;Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);sample.every(function(){calls++;return true;});assert.sameValue(getCalls,0);assert.sameValue(calls,3);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackLength.counted

theorem throwRead : sample "Object.defineProperty(TypedArray.prototype,\"length\",{get:function(){throw new Test262Error();}});testWithTypedArrayConstructors(function(TA,makeCtorArg){Object.defineProperty(TA.prototype,\"length\",{get:function(){throw new Test262Error();}});var sample=new TA(makeCtorArg([9,13,21]));Object.defineProperty(sample,\"length\",{get:function(){throw new Test262Error();},configurable:true});assert.sameValue(sample.findLast(function(){return true;}),21);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackLength.throwRead

theorem wrongKey : sample "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,\"byteLength\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9,13,21]));var calls=0;Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);sample.every(function(){calls++;return true;});assert.sameValue(getCalls,0);assert.sameValue(calls,3);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackLength.wrongKey

theorem unfiltered : sample "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9,13,21]));var calls=0;Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);sample.every(function(){calls++;return true;});assert.sameValue(getCalls,0);assert.sameValue(calls,3);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackLength.unfiltered

theorem spuriousGet : sample "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9,13,21]));var calls=0;Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);sample.every(function(){calls++;return true;});assert.sameValue(getCalls,1);assert.sameValue(calls,3);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackLength.spuriousGet

theorem wrongIndex : sample "Object.defineProperty(TypedArray.prototype,\"length\",{get:function(){throw new Test262Error();}});testWithTypedArrayConstructors(function(TA,makeCtorArg){Object.defineProperty(TA.prototype,\"length\",{get:function(){throw new Test262Error();}});var sample=new TA(makeCtorArg([9,13,21]));Object.defineProperty(sample,\"length\",{get:function(){throw new Test262Error();},configurable:true});assert.sameValue(sample.findLast(function(){return true;}),13);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackLength.wrongIndex

theorem short : sample "var getCalls=0;var desc={get:function getLen(){getCalls++;return 0;}};Object.defineProperty(TypedArray.prototype,\"length\",desc);testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([9,13,21]));var calls=0;Object.defineProperty(TA.prototype,\"length\",desc);Object.defineProperty(sample,\"length\",desc);sample.every(function(){calls++;return false;});assert.sameValue(getCalls,0);assert.sameValue(calls,3);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackLength.short
end JsProof.Test262.TypedCallbackLength
