import Test262TypedStaticAbrupt
import Test262Reflexivity

/-!
Conversion and assignment effects must precede the exception.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticAbrupt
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

open TypedArrayIndex (Snapshot region successive)
open TypedArraySetup (factories)
open DataViews (replay recorded)
open TypedStaticValues (State Memory Batch Source)

open TypedStaticStore (slots request record Valid Committed)

open TypedStaticValues (mapId unsupported exception)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedStaticAbrupt.lexAll
#print axioms JsProof.Test262.TypedStaticAbrupt.parse
#print axioms JsProof.Test262.TypedStaticAbrupt.verify
#print axioms JsProof.Test262.TypedStaticAbrupt.lookup
#print axioms JsProof.Test262.TypedStaticAbrupt.initialized
#print axioms JsProof.Test262.TypedStaticAbrupt.size
#print axioms JsProof.Test262.TypedStaticAbrupt.agrees
#print axioms JsProof.Test262.TypedStaticAbrupt.caught
#print axioms JsProof.Test262.TypedStaticAbrupt.prior
#print axioms JsProof.Test262.TypedStaticAbrupt.checked
#print axioms JsProof.Test262.TypedStaticAbrupt.unmodified
#print axioms JsProof.Test262.TypedStaticAbrupt.verified
#print axioms JsProof.Test262.TypedStaticAbrupt.passBoth
#print axioms JsProof.Test262.TypedPrimitive.raw_iff
#print axioms JsProof.Test262.TypedPrimitive.raw_step
#print axioms JsProof.Test262.TypedPrimitive.normal
#print axioms JsProof.Test262.TypedPrimitive.thrown
#print axioms JsProof.Test262.TypedPrimitive.wrong

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem unit_from : sample "var obj={valueOf(){throw new Test262Error();}};var source=[9,obj,7];testWithTypedArrayConstructors(function(TA){var lastValue;var mapfn=function(kValue){lastValue=kValue;return kValue;};assert.throws(Test262Error,function(){TA.from(source,mapfn);});assert.sameValue(lastValue,obj);assert.throws(Test262Error,function(){TA.from(source);});},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticAbrupt.unit_from

theorem unit_of : sample "testWithBigIntTypedArrayConstructors(function(TA){var lastValue=false;var obj1={valueOf(){lastValue=\"first\";return 7n;}};var obj2={valueOf(){lastValue=\"later\";throw new Test262Error();}};assert.throws(Test262Error,function(){TA.of(obj1,obj2,obj1);});assert.sameValue(lastValue,\"later\");},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticAbrupt.unit_of

theorem unit_reset : sample "var lastValue;var obj1={valueOf(){lastValue=\"first\";return 8;}};var obj2={valueOf(){lastValue=\"later\";throw new Test262Error();}};testWithTypedArrayConstructors(function(TA){lastValue=false;assert.throws(Test262Error,function(){TA.of(obj1,obj2,obj1);});assert.sameValue(lastValue,\"later\");},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticAbrupt.unit_reset

theorem unit_local : sample "var obj={valueOf(){throw new Test262Error();}};testWithBigIntTypedArrayConstructors(function(TA){var source=[4n,obj,7n];var lastValue;var mapfn=function(kValue){lastValue=kValue;return kValue;};assert.throws(Test262Error,function(){TA.from(source,mapfn);});assert.sameValue(lastValue,obj);assert.throws(Test262Error,function(){TA.from(source);});},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticAbrupt.unit_local

theorem unit_wrong : sample "var obj={valueOf(){throw new Test262Error();}};var source=[9n,obj,7];testWithTypedArrayConstructors(function(TA){var lastValue;var mapfn=function(kValue){lastValue=kValue;return kValue;};assert.throws(Test262Error,function(){TA.from(source,mapfn);});assert.sameValue(lastValue,obj);assert.throws(Test262Error,function(){TA.from(source);});},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticAbrupt.unit_wrong

theorem unit_wrongType : sample "testWithBigIntTypedArrayConstructors(function(TA){var lastValue=false;var obj1={valueOf(){lastValue=\"first\";return 7;}};var obj2={valueOf(){lastValue=\"later\";throw new Test262Error();}};assert.throws(Test262Error,function(){TA.of(obj1,obj2,obj1);});assert.sameValue(lastValue,\"later\");},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticAbrupt.unit_wrongType

theorem unit_wrongLast : sample "var lastValue;var obj1={valueOf(){lastValue=\"first\";return 8;}};var obj2={valueOf(){lastValue=\"later\";throw new Test262Error();}};testWithTypedArrayConstructors(function(TA){lastValue=false;assert.throws(Test262Error,function(){TA.of(obj1,obj2,obj1);});assert.sameValue(lastValue,\"first\");},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticAbrupt.unit_wrongLast

theorem unit_order : sample "testWithBigIntTypedArrayConstructors(function(TA){var lastValue=false;var obj1={valueOf(){lastValue=\"first\";return 7n;}};var obj2={valueOf(){lastValue=\"later\";throw new Test262Error();}};assert.throws(Test262Error,function(){TA.of(obj1,obj1,obj2);});assert.sameValue(lastValue,\"later\");},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticAbrupt.unit_order

theorem unit_line : sample "testWithBigIntTypedArrayConstructors(function(TA){var lastValue=false;var obj1={valueOf(){lastValue=\"first\";return\n7n;}};var obj2={valueOf(){lastValue=\"later\";throw new Test262Error();}};assert.throws(Test262Error,function(){TA.of(obj1,obj2,obj1);});assert.sameValue(lastValue,\"later\");},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticAbrupt.unit_line

theorem unit_map : sample "var obj={valueOf(){throw new Test262Error();}};var source=[9,obj,7];testWithTypedArrayConstructors(function(TA){var lastValue;var mapfn=function(kValue){lastValue=kValue;return 0;};assert.throws(Test262Error,function(){TA.from(source,mapfn);});assert.sameValue(lastValue,obj);assert.throws(Test262Error,function(){TA.from(source);});},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticAbrupt.unit_map

theorem unit_missed : sample "var obj={valueOf(){throw new Test262Error();}};var source=[9,obj,7];testWithTypedArrayConstructors(function(TA){var lastValue;var mapfn=function(kValue){lastValue=kValue;return kValue;};assert.throws(Test262Error,function(){TA.from(source,mapfn);});assert.sameValue(lastValue,obj);assert.throws(Test262Error,function(){TA.from(source,mapfn);});},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticAbrupt.unit_missed
end JsProof.Test262.TypedStaticAbrupt
