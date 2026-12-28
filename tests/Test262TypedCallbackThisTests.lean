import Test262TypedCallbackThis
import Test262Reflexivity

/-!
Case-sensitive mode checks and assignment observations.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackThis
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

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedCallbackThis.lexAll
#print axioms JsProof.Test262.TypedCallbackThis.parse
#print axioms JsProof.Test262.TypedCallbackThis.verify
#print axioms JsProof.Test262.TypedCallbackThis.sound
#print axioms JsProof.Test262.TypedCallbackThis.passOne

def sample (mode : Bool) (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify mode)
  | _ => false

theorem strict : sample true "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([7]));var result;sample.findIndex(function(){result=this;});assert.sameValue(result,undefined);var o={};sample.findIndex(function(){result=this;},o);assert.sameValue(result,o);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackThis.strict

theorem sloppy : sample false "var T=this;testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([7]));var result;sample.findIndex(function(){result=this;});assert.sameValue(result,T);result=null;sample.findIndex(function(){result=this;},undefined);assert.sameValue(result,T);var o={};result=null;sample.findIndex(function(){result=this;},o);assert.sameValue(result,o);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackThis.sloppy

theorem reversed : sample false "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([7]));var result;sample.findIndex(function(){result=this;});assert.sameValue(result,undefined);var o={};sample.findIndex(function(){result=this;},o);assert.sameValue(result,o);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackThis.reversed

theorem global : sample false "var T=this;testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([7]));var result;sample.findIndex(function(){result=this;});assert.sameValue(result,undefined);result=null;sample.findIndex(function(){result=this;},undefined);assert.sameValue(result,T);var o={};result=null;sample.findIndex(function(){result=this;},o);assert.sameValue(result,o);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackThis.global

theorem count : sample true "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([7,8]));var result;sample.findIndex(function(){result=this;});assert.sameValue(result,undefined);var o={};sample.findIndex(function(){result=this;},o);assert.sameValue(result,o);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackThis.count

theorem object : sample true "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([7]));var result;sample.findIndex(function(){result=this;});assert.sameValue(result,undefined);var o={};sample.findIndex(function(){result=this;},o);assert.sameValue(result,undefined);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackThis.object
end JsProof.Test262.TypedCallbackThis
