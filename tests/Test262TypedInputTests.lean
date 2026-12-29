import Test262TypedInput
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInput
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
open TypedArrays.ObjectInput (Constructs evaluate)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)
open TypedStaticGate (State Event Memory iteratorKey ordinary errorObject emit exception
  unsupported fresh thrown Threw)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedInput.lexAll
#print axioms JsProof.Test262.TypedInput.parse
#print axioms JsProof.Test262.TypedInput.verify
#print axioms JsProof.Test262.TypedInput.generator
#print axioms JsProof.Test262.TypedInput.updated
#print axioms JsProof.Test262.TypedInput.executed
#print axioms JsProof.Test262.TypedInput.verified
#print axioms JsProof.Test262.TypedInput.passBoth

#print axioms JsProof.Objects.TypedArrays.ObjectInput.build_iff
#print axioms JsProof.Objects.TypedArrays.ObjectInput.tick_iff
#print axioms JsProof.Objects.TypedArrays.ObjectInput.sound
#print axioms JsProof.Objects.TypedArrays.ObjectInput.Runs.complete
#print axioms JsProof.Objects.TypedArrays.ObjectInput.Runs.unique
#print axioms JsProof.Objects.TypedArrays.ObjectInput.evaluated
#print axioms JsProof.Objects.TypedArrays.ObjectInput.Constructs.complete
#print axioms JsProof.Objects.TypedArrays.ObjectInput.Constructs.unique
#print axioms JsProof.Objects.TypedArrays.ObjectInput.method_throw
#print axioms JsProof.Objects.TypedArrays.ObjectInput.noncallable
#print axioms JsProof.Objects.TypedArrays.ObjectInput.advance_throw
#print axioms JsProof.Objects.TypedArrays.ObjectInput.Runs.before_allocation
#print axioms JsProof.Objects.TypedArrays.ObjectInput.Constructs.before_allocation

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem uncallable : probe "var obj=function(){};testWithTypedArrayConstructors(function(TA){obj[Symbol.iterator]={};assert.throws(TypeError,function(){new TA(obj);},'test');obj[Symbol.iterator]=true;assert.throws(TypeError,function(){new TA(obj);},'test');obj[Symbol.iterator]=42;assert.throws(TypeError,function(){new TA(obj);},'test');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInput.uncallable

theorem pull : probe "testWithBigIntTypedArrayConstructors(function(TA){var obj=(function*(){yield 0;throw new Test262Error();})();assert.throws(Test262Error,function(){new TA(obj);},'test');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInput.pull

theorem early : probe "testWithBigIntTypedArrayConstructors(function(TA){var obj=(function*(){yield 0;throw new Test262Error();})();assert.throws(TypeError,function(){new TA(obj);},'test');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInput.early

theorem symbol : probe "var obj={length:Symbol('1')};testWithTypedArrayConstructors(function(TA){assert.throws(TypeError,function(){new TA(obj);},'test');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInput.symbol

theorem getter : probe "var obj=function(){};Object.defineProperty(obj,Symbol.iterator,{get(){throw new Test262Error();}});testWithBigIntTypedArrayConstructors(function(TA){assert.throws(Test262Error,function(){new TA(obj);},'test');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInput.getter

theorem abruptSize : probe "var obj={};Object.defineProperty(obj,'length',{get(){throw new Test262Error();}});testWithTypedArrayConstructors(function(TA){assert.throws(Test262Error,function(){new TA(obj);},'test');},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedInput.abruptSize

theorem noncallableWrong : probe "var obj=function(){};testWithTypedArrayConstructors(function(TA){obj[Symbol.iterator]={};assert.throws(Test262Error,function(){new TA(obj);},'test');obj[Symbol.iterator]=true;assert.throws(Test262Error,function(){new TA(obj);},'test');obj[Symbol.iterator]=42;assert.throws(Test262Error,function(){new TA(obj);},'test');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInput.noncallableWrong

theorem line : probe "testWithTypedArrayConstructors(function(TA){var obj=(function*(){yield\n0;throw new Test262Error();})();assert.throws(Test262Error,function(){new TA(obj);},'test');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInput.line

theorem unexpected : probe "var obj=function(){};Object.defineProperty(obj,Symbol.iterator,{get(){throw new Test262Error();}});testWithBigIntTypedArrayConstructors(function(TA){assert.throws(Test262Error,function(){new TA({});},'test');},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInput.unexpected

theorem wrongHelper : probe "var obj={};Object.defineProperty(obj,'length',{get(){throw new Test262Error();}});testWithTypedArrayConstructors(function(TA){assert.throws(Test262Error,function(){new TA(obj);},'test');},null,['arraylike']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedInput.wrongHelper
end JsProof.Test262.TypedInput
