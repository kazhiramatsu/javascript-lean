import Test262TypedInputWidth
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputBig
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Frame Phase End)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open Assign (lengthKey indexKey)
open TypedStaticGate (iteratorKey ordinary errorObject)
open TypedStaticGate.Id (typed customProto src iter getter record openIt next)
open TypedInput (request)
open ByteConversions (Column)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize lane)
open TypedInputCells (State Memory Event Place Stored Raised raised compatible ops base emit
  exception unsupported member caught stored)
open TypedInputHooks (Stage route)
open TypedSetBigInt (Command Answer)
open TypedSetGate.Read (literal)
open TypedSetBigInt.Read (tests value power nextLine)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedInputBig.lexAll
#print axioms JsProof.Test262.TypedInputBig.parse
#print axioms JsProof.Test262.TypedInputBig.verify
#print axioms JsProof.Test262.TypedInputBig.simulation
#print axioms JsProof.Test262.TypedInputBig.converts
#print axioms JsProof.Test262.TypedInputBig.answered
#print axioms JsProof.Test262.TypedInputBig.derived
#print axioms JsProof.Test262.TypedInputBig.any_number
#print axioms JsProof.Test262.TypedInputBig.power
#print axioms JsProof.Test262.TypedInputBig.cases_checked
#print axioms JsProof.Test262.TypedInputBig.instantiated
#print axioms JsProof.Test262.TypedInputBig.verified
#print axioms JsProof.Test262.TypedInputBig.passBoth

def probeScript (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem numbersUniform : probeScript "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){assert.throws(TypeError,function(){new TA(makeCtorArg([Math.pow(2,63)]));},'power');assert.throws(TypeError,function(){new TA(makeCtorArg([NaN]));},'nonfinite');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInputBig.numbersUniform

theorem wrongNumberClass : probeScript "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){assert.throws(SyntaxError,function(){new TA(makeCtorArg([Math.pow(2,63)]));},'power');});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInputBig.wrongNumberClass

theorem mixedCase : probeScript "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var typedArray=new TA(makeCtorArg(['1',false]));assert.sameValue(typedArray[0],1n);assert.sameValue(typedArray[1],0n);assert.throws(SyntaxError,function(){new TA(makeCtorArg(['1.1']));},'float');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInputBig.mixedCase

theorem wrongType : probeScript "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){assert.throws(TypeError,function(){new TA(makeCtorArg(['1e7']));},'syntax');});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInputBig.wrongType

theorem symbolBoundary : probeScript "var s=Symbol()\ntestWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){assert.throws(TypeError,function(){new TA(makeCtorArg([s]));},'bad');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInputBig.symbolBoundary

theorem unknownSymbol : probeScript "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){assert.throws(TypeError,function(){new TA(makeCtorArg([s]));},'bad');});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInputBig.unknownSymbol
def width (s : String) :=
  match lexAll s with
  | .ok ts => (TypedInputWidth.parse ts).any TypedInputWidth.verify
  | _ => false

theorem unsigned : width "var vals=[18446744073709551617n,-1n,];var typedArray=new BigUint64Array(vals);assert.sameValue(typedArray[0],1n,'a');assert.sameValue(typedArray[1],18446744073709551615n,'b');" = true := by kernel_rfl
theorem signed : width "var vals=[18446744073709551617n,-1n,];var typedArray=new BigInt64Array(vals);assert.sameValue(typedArray[0],1n,'a');assert.sameValue(typedArray[1],-1n,'b');" = true := by kernel_rfl
theorem mismatch : width "var vals=[18446744073709551617n,-1n,];var typedArray=new BigInt64Array(vals);assert.sameValue(typedArray[0],1n,'a');assert.sameValue(typedArray[1],18446744073709551615n,'b');" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInputWidth.passBoth
#print axioms JsProof.Test262.TypedInputBig.unsigned
#print axioms JsProof.Test262.TypedInputBig.signed
#print axioms JsProof.Test262.TypedInputBig.mismatch
end JsProof.Test262.TypedInputBig
