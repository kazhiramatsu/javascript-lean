import Test262TypedInputHooks
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputHooks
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
open TypedStaticGate.Id (arrayProto valueOf method list)
open Iteration.Indexed (Cursor)
open ArraySearch (limit)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedInputHooks.lexAll
#print axioms JsProof.Test262.TypedInputHooks.parse
#print axioms JsProof.Test262.TypedInputHooks.verify
#print axioms JsProof.Test262.TypedInputHooks.installed
#print axioms JsProof.Test262.TypedInputHooks.advanced
#print axioms JsProof.Test262.TypedInputHooks.provided
#print axioms JsProof.Test262.TypedInputHooks.exact_first
#print axioms JsProof.Test262.TypedInputHooks.checked
#print axioms JsProof.Test262.TypedInputHooks.buffer_failed_inside
#print axioms JsProof.Test262.TypedInputHooks.verified
#print axioms JsProof.Test262.TypedInputHooks.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem exoticObject : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new Int8Array(1);var toPrimitive=0;var valueOf=0;sample[Symbol.toPrimitive]=function(){toPrimitive++;return {};};sample.valueOf=function(){valueOf++;};assert.throws(TypeError,function(){new TA(makeCtorArg([6,sample]));},'conversion');assert.sameValue(toPrimitive,1,'calls');assert.sameValue(valueOf,0,'calls');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInputHooks.exoticObject

theorem exoticThrow : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new Int8Array(1);var toPrimitive=0;var valueOf=0;sample[Symbol.toPrimitive]=function(){toPrimitive++;throw new Test262Error();};sample.valueOf=function(){valueOf++;};assert.throws(Test262Error,function(){new TA(makeCtorArg([6n,sample]));},'conversion');assert.sameValue(toPrimitive,1,'calls');assert.sameValue(valueOf,0,'calls');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInputHooks.exoticThrow

theorem conversion : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new Int8Array(1);var valueOf=0;var toString=0;sample.valueOf=function(){valueOf++;return {};};sample.toString=function(){toString++;throw new Test262Error();};assert.throws(Test262Error,function(){new TA(makeCtorArg([6n,sample]));},'conversion');assert.sameValue(valueOf,1,'calls');assert.sameValue(toString,1,'calls');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInputHooks.conversion

theorem ordinaryObject : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new Int8Array(1);var valueOf=0;var toString=0;sample.valueOf=function(){valueOf++;return {};};sample.toString=function(){toString++;return {};};assert.throws(TypeError,function(){new TA(makeCtorArg([6,sample]));},'conversion');assert.sameValue(valueOf,1,'calls');assert.sameValue(toString,1,'calls');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInputHooks.ordinaryObject

theorem numericError : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new Int8Array(1);var valueOf=0;sample.valueOf=function(){valueOf++;throw new Test262Error();};assert.throws(Test262Error,function(){new TA(makeCtorArg([6,sample]));},'conversion');assert.sameValue(valueOf,1,'calls');});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInputHooks.numericError

theorem fallsThrough : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new Int8Array(1);var toPrimitive=0;var valueOf=0;sample[Symbol.toPrimitive]=function(){toPrimitive++;return {};};sample.valueOf=function(){valueOf++;};assert.throws(TypeError,function(){new TA(makeCtorArg([6n,sample]));},'conversion');assert.sameValue(toPrimitive,1,'calls');assert.sameValue(valueOf,1,'calls');});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInputHooks.fallsThrough

theorem wrongType : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new Int8Array(1);var valueOf=0;var toString=0;sample.valueOf=function(){valueOf++;return {};};sample.toString=function(){toString++;return {};};assert.throws(Test262Error,function(){new TA(makeCtorArg([6,sample]));},'conversion');assert.sameValue(valueOf,1,'calls');assert.sameValue(toString,1,'calls');});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInputHooks.wrongType

theorem wrongKind : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new Int8Array(1);var valueOf=0;var toString=0;sample.valueOf=function(){valueOf++;return {};};sample.toString=function(){toString++;throw new Test262Error();};assert.throws(Test262Error,function(){new TA(makeCtorArg([6,sample]));},'conversion');assert.sameValue(valueOf,1,'calls');assert.sameValue(toString,1,'calls');});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInputHooks.wrongKind

theorem line : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new Int8Array(1);var toPrimitive=0;var valueOf=0;sample[Symbol.toPrimitive]=function(){toPrimitive++;throw\nnew Test262Error();};sample.valueOf=function(){valueOf++;};assert.throws(Test262Error,function(){new TA(makeCtorArg([6,sample]));},'conversion');assert.sameValue(toPrimitive,1,'calls');assert.sameValue(valueOf,0,'calls');});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInputHooks.line

theorem overflow : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new Int8Array(1);var toPrimitive=0;var valueOf=0;sample[Symbol.toPrimitive]=function(){toPrimitive++;throw new Test262Error();};sample.valueOf=function(){valueOf++;};assert.throws(Test262Error,function(){new TA(makeCtorArg([15n,sample]));},'conversion');assert.sameValue(toPrimitive,1,'calls');assert.sameValue(valueOf,0,'calls');});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInputHooks.overflow
end JsProof.Test262.TypedInputHooks
