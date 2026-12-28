import Test262TypedStaticValues
import Test262Reflexivity

/-!
Array holes, constructor identity, mapper calls and exact IEEE or BigInt conversions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticValues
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
open TypedArrays.Static (Context Input Frame Phase End Ops Runs run)
open TypedArrays.Species (number)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)


open TypedStaticGate (Method)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Encoding Update)
open TypedArraySetup (Request)

open Iteration.Indexed (Cursor)
open TypedStaticGate (iteratorKey ordinary errorObject intrinsic concrete)
open TypedColumn (normalize image)
open TypedArrays.Static (Compatible)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedStaticValues.lexAll
#print axioms JsProof.Test262.TypedStaticValues.parse
#print axioms JsProof.Test262.TypedStaticValues.verify
#print axioms JsProof.Test262.TypedStaticValues.size
#print axioms JsProof.Test262.TypedStaticValues.extent
#print axioms JsProof.Test262.TypedStaticValues.present
#print axioms JsProof.Test262.TypedStaticValues.missing
#print axioms JsProof.Test262.TypedStaticValues.expected
#print axioms JsProof.Test262.TypedStaticValues.compatible
#print axioms JsProof.Test262.TypedStaticValues.stepped
#print axioms JsProof.Test262.TypedStaticValues.lookup
#print axioms JsProof.Test262.TypedStaticValues.created
#print axioms JsProof.Test262.TypedStaticValues.Supported.bound
#print axioms JsProof.Test262.TypedStaticValues.Supported.allocated
#print axioms JsProof.Test262.TypedStaticValues.write_advanced
#print axioms JsProof.Test262.TypedStaticValues.views
#print axioms JsProof.Test262.TypedStaticValues.signal
#print axioms JsProof.Test262.TypedStaticValues.observed
#print axioms JsProof.Test262.TypedStaticValues.member
#print axioms JsProof.Test262.TypedStaticValues.certified
#print axioms JsProof.Test262.TypedStaticValues.completed
#print axioms JsProof.Test262.TypedStaticValues.verified
#print axioms JsProof.Test262.TypedStaticValues.passBoth
#print axioms JsProof.Objects.TypedArrays.Static.Compatible.invokeEq
#print axioms JsProof.Objects.TypedArrays.Static.Compatible.performEq
#print axioms JsProof.Objects.TypedArrays.Static.Compatible.callableEq
#print axioms JsProof.Objects.TypedArrays.Static.Compatible.constructorEq
#print axioms JsProof.Objects.TypedArrays.Static.Compatible.beginEq
#print axioms JsProof.Objects.TypedArrays.Static.Compatible.actionEq
#print axioms JsProof.Objects.TypedArrays.Static.Compatible.tickEq
#print axioms JsProof.Objects.TypedArrays.Static.Compatible.runEq
#print axioms JsProof.Objects.TypedArrays.Static.Compatible.transport

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem unit_normal : sample "testWithTypedArrayConstructors(function(TA){var result=TA.of(2,3,null);assert.sameValue(result.length,3);assert.sameValue(result[0],2);assert.sameValue(result[1],3);assert.sameValue(result[2],0);assert.sameValue(result.constructor,TA);assert.sameValue(Object.getPrototypeOf(result),TA.prototype);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_normal

theorem unit_empty : sample "testWithBigIntTypedArrayConstructors(function(TA){var result=TA.from([]);assert.sameValue(result.length,0);assert.sameValue(result.constructor,TA);assert.sameValue(Object.getPrototypeOf(result),TA.prototype);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_empty

theorem unit_sparse : sample "var source=[,2,,];testWithTypedArrayConstructors(function(TA,makeCtorArg){var result=TA.from(source);assert.sameValue(result.length,3);assert.sameValue(result[0],NaN);assert.sameValue(result[1],2);assert.sameValue(result[2],NaN);assert.sameValue(result.constructor,TA);assert.sameValue(Object.getPrototypeOf(result),TA.prototype);},floatArrayConstructors);testWithTypedArrayConstructors(function(TA,makeCtorArg){var result=TA.from(source);assert.sameValue(result.length,3);assert.sameValue(result[0],0);assert.sameValue(result[1],2);assert.sameValue(result[2],0);assert.sameValue(result.constructor,TA);assert.sameValue(Object.getPrototypeOf(result),TA.prototype);},intArrayConstructors);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_sparse

theorem unit_custom : sample "testWithBigIntTypedArrayConstructors(function(TA){var called=0;var ctor=function(len){assert.sameValue(arguments.length,1);called++;return new TA(len);};var result=TA.of.call(ctor,3n,5n);assert.sameValue(result.length,2);assert.sameValue(result[0],3n);assert.sameValue(result[1],5n);assert.sameValue(result.constructor,TA);assert.sameValue(Object.getPrototypeOf(result),TA.prototype);assert.sameValue(called,1);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_custom

theorem unit_times : sample "testWithTypedArrayConstructors(function(TA){var mapfn=function(kValue){return kValue*2;};var result=TA.from([5,6],mapfn);assert.sameValue(result.length,2);assert.sameValue(result[0],10);assert.sameValue(result[1],12);assert.sameValue(result.constructor,TA);assert.sameValue(Object.getPrototypeOf(result),TA.prototype);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_times

theorem unit_big : sample "var source={'0':1n,'1':5n,length:2};testWithBigIntTypedArrayConstructors(function(TA){var result=TA.from(source);assert.sameValue(result.length,2);assert.sameValue(result[0],1n);assert.sameValue(result[1],5n);assert.sameValue(result.constructor,TA);assert.sameValue(Object.getPrototypeOf(result),TA.prototype);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_big

theorem unit_nan : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var result=TA.of(undefined,NaN,-0);assert.sameValue(result.length,3);assert.sameValue(result[0],NaN);assert.sameValue(result[1],NaN);assert.sameValue(result[2],-0);assert.sameValue(result.constructor,TA);assert.sameValue(Object.getPrototypeOf(result),TA.prototype);},floatArrayConstructors);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_nan

theorem unit_missing : sample "testWithBigIntTypedArrayConstructors(function(TA){assert.throws(TypeError,function(){TA.from([,7n]);});},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_missing

theorem unit_symbol : sample "var s=Symbol('1');testWithTypedArrayConstructors(function(TA){assert.throws(TypeError,function(){TA.of(s);},'type');},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_symbol

theorem unit_thrown : sample "var source={'0':1,length:3};var mapfn=function(){throw new Test262Error();};testWithTypedArrayConstructors(function(TA){assert.throws(Test262Error,function(){TA.from(source,mapfn);},\"failure\");},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_thrown

theorem unit_read : sample "var source={length:1};Object.defineProperty(source,'0',{get(){throw new Test262Error();}});testWithBigIntTypedArrayConstructors(function(TA){assert.throws(Test262Error,function(){TA.from(source);},\"failure\");},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_read

theorem unit_wrongMapper : sample "testWithTypedArrayConstructors(function(TA){var mapfn=function(kValue){return kValue*3;};var result=TA.from([5,6],mapfn);assert.sameValue(result.length,2);assert.sameValue(result[0],10);assert.sameValue(result[1],12);assert.sameValue(result.constructor,TA);assert.sameValue(Object.getPrototypeOf(result),TA.prototype);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_wrongMapper

theorem unit_wrongLength : sample "testWithBigIntTypedArrayConstructors(function(TA){var called=0;var ctor=function(len){assert.sameValue(arguments.length,1);called++;return new TA(len);};var result=TA.of.call(ctor,3n,5n);assert.sameValue(result.length,3);assert.sameValue(result[0],3n);assert.sameValue(result[1],5n);assert.sameValue(result.constructor,TA);assert.sameValue(Object.getPrototypeOf(result),TA.prototype);assert.sameValue(called,1);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_wrongLength

theorem unit_wrongCount : sample "testWithBigIntTypedArrayConstructors(function(TA){var called=0;var ctor=function(len){assert.sameValue(arguments.length,1);called++;return new TA(len);};var result=TA.of.call(ctor,3n,5n);assert.sameValue(result.length,2);assert.sameValue(result[0],3n);assert.sameValue(result[1],5n);assert.sameValue(result.constructor,TA);assert.sameValue(Object.getPrototypeOf(result),TA.prototype);assert.sameValue(called,2);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_wrongCount

theorem unit_wrongNaN : sample "var source=[,2,,];testWithTypedArrayConstructors(function(TA,makeCtorArg){var result=TA.from(source);assert.sameValue(result.length,3);assert.sameValue(result[0],0);assert.sameValue(result[1],2);assert.sameValue(result[2],NaN);assert.sameValue(result.constructor,TA);assert.sameValue(Object.getPrototypeOf(result),TA.prototype);},floatArrayConstructors);testWithTypedArrayConstructors(function(TA,makeCtorArg){var result=TA.from(source);assert.sameValue(result.length,3);assert.sameValue(result[0],0);assert.sameValue(result[1],2);assert.sameValue(result[2],0);assert.sameValue(result.constructor,TA);assert.sameValue(Object.getPrototypeOf(result),TA.prototype);},intArrayConstructors);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_wrongNaN

theorem unit_wrongZero : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var result=TA.of(-0);assert.sameValue(result.length,1);assert.sameValue(result[0],0);assert.sameValue(result.constructor,TA);assert.sameValue(Object.getPrototypeOf(result),TA.prototype);},floatArrayConstructors);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_wrongZero

theorem unit_badAssert : sample "testWithTypedArrayConstructors(function(TA){var result=TA.of(0);assert.sameValue(result.length,1);assert.sameValue(result[1],0);assert.sameValue(result.constructor,TA);assert.sameValue(Object.getPrototypeOf(result),TA.prototype);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_badAssert

theorem unit_wrongReturn : sample "testWithTypedArrayConstructors(function(TA){var mapfn=function(kValue){return\nkValue*2;};var result=TA.from([5,6],mapfn);assert.sameValue(result.length,2);assert.sameValue(result[0],10);assert.sameValue(result[1],12);assert.sameValue(result.constructor,TA);assert.sameValue(Object.getPrototypeOf(result),TA.prototype);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticValues.unit_wrongReturn
end JsProof.Test262.TypedStaticValues
