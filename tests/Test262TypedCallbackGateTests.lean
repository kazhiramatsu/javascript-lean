import Test262TypedCallbackGate
import Test262Reflexivity

/-!
Checks for true non-callables, a real function, and parse traps.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackGate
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
open TypedArrayStates (Layout)
open TypedCallback (lookup Inherited)
open TypedCallback.Read (method family named finish raises simple)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedCallbackGate.lexAll
#print axioms JsProof.Test262.TypedCallbackGate.parse
#print axioms JsProof.Test262.TypedCallbackGate.verify
#print axioms JsProof.Test262.TypedCallbackGate.not_a_function
#print axioms JsProof.Test262.TypedCallbackGate.rejects
#print axioms JsProof.Test262.TypedCallbackGate.receiver_first
#print axioms JsProof.Test262.TypedCallbackGate.sound
#print axioms JsProof.Test262.TypedCallbackGate.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem badOperands : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(TypeError,function(){sample.findLast(/./);});assert.throws(TypeError,function(){sample.reduce({});});assert.throws(TypeError,function(){sample.forEach(sample);});assert.throws(TypeError,function(){sample.reduceRight(undefined);});assert.throws(TypeError,function(){sample.some([]);});});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackGate.badOperands

theorem badSymbol : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));assert.throws(TypeError,function(){sample.map(Symbol(\"arg\"));});assert.throws(TypeError,function(){sample.filter(NaN);});assert.throws(TypeError,function(){sample.every();});});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackGate.badSymbol

theorem callable : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));assert.throws(TypeError,function(){sample.map(function(){});});});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackGate.callable

theorem regexpFlags : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(TypeError,function(){sample.findLast(/./ig);});assert.throws(TypeError,function(){sample.reduce({});});assert.throws(TypeError,function(){sample.forEach(sample);});assert.throws(TypeError,function(){sample.reduceRight(undefined);});assert.throws(TypeError,function(){sample.some([]);});});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackGate.regexpFlags

theorem wrongError : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(Test262Error,function(){sample.findLast(/./);});assert.throws(TypeError,function(){sample.reduce({});});assert.throws(TypeError,function(){sample.forEach(sample);});assert.throws(TypeError,function(){sample.reduceRight(undefined);});assert.throws(TypeError,function(){sample.some([]);});});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackGate.wrongError

theorem truncated : sample "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(TypeError,function(){sample.findLast(/./);});assert.throws(TypeError,function(){sample.reduce({});});assert.throws(TypeError,function(){sample.forEach(sample);});assert.throws(TypeError,function(){sample.reduceRight(undefined);});assert.throws(TypeError,function(){sample.some([]);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedCallbackGate.truncated
end JsProof.Test262.TypedCallbackGate
