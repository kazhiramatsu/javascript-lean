import Test262TypedStaticGate
import Test262Reflexivity

/-!
Distinguish call and construction failures, iterator steps, conversion and unsupported argument lists.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticGate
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


set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedStaticGate.lexAll
#print axioms JsProof.Test262.TypedStaticGate.parse
#print axioms JsProof.Test262.TypedStaticGate.verify
#print axioms JsProof.Test262.TypedStaticGate.resolved
#print axioms JsProof.Test262.TypedStaticGate.constructor_distinction
#print axioms JsProof.Test262.TypedStaticGate.throws_iff
#print axioms JsProof.Test262.TypedStaticGate.executed
#print axioms JsProof.Test262.TypedStaticGate.verified
#print axioms JsProof.Test262.TypedStaticGate.passBoth
#print axioms JsProof.Objects.TypedArrays.Static.invoke_iff
#print axioms JsProof.Objects.TypedArrays.Static.perform_iff
#print axioms JsProof.Objects.TypedArrays.Static.tick_iff
#print axioms JsProof.Objects.TypedArrays.Static.sound
#print axioms JsProof.Objects.TypedArrays.Static.Runs.complete
#print axioms JsProof.Objects.TypedArrays.Static.Runs.unique
#print axioms JsProof.Objects.TypedArrays.Static.invalid_ctor
#print axioms JsProof.Objects.TypedArrays.Static.invalid_mapper
#print axioms JsProof.Objects.TypedArrays.Static.successful
#print axioms JsProof.Objects.TypedArrays.Static.after_exhaustion
#print axioms JsProof.Objects.TypedArrays.Static.failed_pull
#print axioms JsProof.Objects.TypedArrays.Static.bad_constructor
#print axioms JsProof.Objects.TypedArrays.Static.map_step
#print axioms JsProof.Objects.TypedArrays.Static.write_error

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem unit_iteratorValue : sample "var iter={};iter[Symbol.iterator]=function(){return { next:function(){var result={}; Object.defineProperty(result,\"value\",{get:function(){throw new Test262Error();}});return result;} }; };testWithBigIntTypedArrayConstructors(function(TA){assert.throws(Test262Error,function(){TA.from(iter);},\"synthetic check\");},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_iteratorValue

theorem unit_getter : sample "var iter={};Object.defineProperty(iter,Symbol.iterator,{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){TypedArray.from(iter);},\"synthetic check\");" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_getter

theorem unit_iteration : sample "var iter={};iter[Symbol.iterator]=function(){throw new Test262Error();};testWithTypedArrayConstructors(function(TA){assert.throws(Test262Error,function(){TA.from(iter);},\"synthetic check\");},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_iteration

theorem unit_step : sample "var iter={};iter[Symbol.iterator]=function(){return { next:function(){throw new Test262Error();} }; };assert.throws(Test262Error,function(){TypedArray.from(iter);},\"synthetic check\");" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_step

theorem unit_badLength : sample "var arrayLike={length:{}};arrayLike.length={valueOf:function(){throw new Test262Error();}};testWithTypedArrayConstructors(function(TA){assert.throws(Test262Error,function(){TA.from(arrayLike);},\"synthetic check\");},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_badLength

theorem unit_lengthGet : sample "var arrayLike={};Object.defineProperty(arrayLike,\"length\",{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){TypedArray.from(arrayLike);},\"synthetic check\");" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_lengthGet

theorem unit_skipped : sample "var getIterator=0;var arrayLike={};Object.defineProperty(arrayLike,Symbol.iterator,{get:function(){getIterator++;}});testWithTypedArrayConstructors(function(TA){assert.throws(TypeError,function(){TA.from(arrayLike,9);},\"synthetic check\");assert.throws(TypeError,function(){TA.from(arrayLike,[]);},\"synthetic check\");var s=Symbol(\"1\");assert.throws(TypeError,function(){TA.from(arrayLike,s);},\"synthetic check\");assert.sameValue(getIterator,0);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_skipped

theorem unit_detached : sample "testWithBigIntTypedArrayConstructors(function(TA){var from=TA.from;assert.throws(TypeError,function(){from([]);},\"synthetic check\");},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_detached

theorem unit_custom : sample "testWithBigIntTypedArrayConstructors(function(TA){var called=0;var ctor=function(){called++;throw new Test262Error();};assert.throws(Test262Error,function(){TA.of.call(ctor,15n);},\"synthetic check\");assert.sameValue(called,1);},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_custom

theorem unit_ordinary : sample "testWithTypedArrayConstructors(function(TA){var ctor=function(){};assert.throws(TypeError,function(){TA.of.call(ctor,7);},\"synthetic check\");},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_ordinary

theorem unit_ordinaryEmpty : sample "testWithTypedArrayConstructors(function(TA){var ctor=function(){};assert.throws(TypeError,function(){TA.from.call(ctor,[]);},\"synthetic check\");},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_ordinaryEmpty

theorem unit_concise : sample "var m={m(){}}.m;testWithTypedArrayConstructors(function(TA){assert.throws(TypeError,function(){TA.of.call(m,15);},\"synthetic check\");},null,[\"passthrough\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_concise

theorem unit_skippedWrongCount : sample "var getIterator=0;var arrayLike={};Object.defineProperty(arrayLike,Symbol.iterator,{get:function(){getIterator++;}});testWithTypedArrayConstructors(function(TA){assert.throws(TypeError,function(){TA.from(arrayLike,9);},\"synthetic check\");assert.throws(TypeError,function(){TA.from(arrayLike,[]);},\"synthetic check\");var s=Symbol(\"1\");assert.throws(TypeError,function(){TA.from(arrayLike,s);},\"synthetic check\");assert.sameValue(getIterator,1);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_skippedWrongCount

theorem unit_wrongCaught : sample "testWithBigIntTypedArrayConstructors(function(TA){var called=0;var ctor=function(){called++;throw new Test262Error();};assert.throws(TypeError,function(){TA.of.call(ctor,15n);},\"synthetic check\");assert.sameValue(called,1);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_wrongCaught

theorem unit_wrongCtor : sample "testWithBigIntTypedArrayConstructors(function(TA){var called=0;var ctor=function(){called++;throw new Test262Error();};assert.throws(Test262Error,function(){TA.of.call(ctor,15n);},\"synthetic check\");assert.sameValue(called,0);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_wrongCtor

theorem unit_callable : sample "var getIterator=0;var arrayLike={};Object.defineProperty(arrayLike,Symbol.iterator,{get:function(){getIterator++;}});testWithTypedArrayConstructors(function(TA){assert.throws(TypeError,function(){TA.from(arrayLike,undefined);},\"synthetic check\");assert.throws(TypeError,function(){TA.from(arrayLike,[]);},\"synthetic check\");var s=Symbol(\"1\");assert.throws(TypeError,function(){TA.from(arrayLike,s);},\"synthetic check\");assert.sameValue(getIterator,0);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_callable

theorem unit_lineBreak : sample "testWithBigIntTypedArrayConstructors(function(TA){var called=0;var ctor=function(){called\n++;throw new Test262Error();};assert.throws(Test262Error,function(){TA.of.call(ctor,15n);},\"synthetic check\");assert.sameValue(called,1);},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_lineBreak

theorem unit_unknownSource : sample "var iter={};Object.defineProperty(iter,Symbol.iterator,{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){TypedArray.from(arrayLike);},\"synthetic check\");" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_unknownSource

theorem unit_lineReturn : sample "var iter={};iter[Symbol.iterator]=function(){return { next:function(){var result={}; Object.defineProperty(result,\"value\",{get:function(){throw new Test262Error();}});return\nresult;} }; };testWithBigIntTypedArrayConstructors(function(TA){assert.throws(Test262Error,function(){TA.from(iter);},\"synthetic check\");},null,[\"passthrough\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedStaticGate.unit_lineReturn
end JsProof.Test262.TypedStaticGate
