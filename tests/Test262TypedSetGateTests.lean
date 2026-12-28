import Test262TypedSetGate
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSetGate.lexAll
#print axioms JsProof.Test262.TypedSetGate.parse
#print axioms JsProof.Test262.TypedSetGate.verify
#print axioms JsProof.Test262.TypedSetGate.after_throw
#print axioms JsProof.Test262.TypedSetGate.number_before
#print axioms JsProof.Test262.TypedSetGate.noWrite
#print axioms JsProof.Test262.TypedSetGate.noCopy
#print axioms JsProof.Test262.TypedSetGate.lookup
#print axioms JsProof.Test262.TypedSetGate.content
#print axioms JsProof.Test262.TypedSetGate.length
#print axioms JsProof.Test262.TypedSetGate.rebase
#print axioms JsProof.Test262.TypedSetGate.represented
#print axioms JsProof.Test262.TypedSetGate.observed
#print axioms JsProof.Test262.TypedSetGate.completed
#print axioms JsProof.Test262.TypedSetGate.sequence
#print axioms JsProof.Test262.TypedSetGate.verified
#print axioms JsProof.Test262.TypedSetGate.passBoth
#print axioms JsProof.Objects.TypedArrays.Transfer.invoke_iff
#print axioms JsProof.Objects.TypedArrays.Transfer.perform_iff
#print axioms JsProof.Objects.TypedArrays.Transfer.tick_iff
#print axioms JsProof.Objects.TypedArrays.Transfer.sound
#print axioms JsProof.Objects.TypedArrays.Transfer.Runs.complete
#print axioms JsProof.Objects.TypedArrays.Transfer.Runs.unique
#print axioms JsProof.Objects.TypedArrays.Transfer.inspect_iff
#print axioms JsProof.Objects.TypedArrays.Transfer.rejected
#print axioms JsProof.Objects.TypedArrays.Transfer.initial
#print axioms JsProof.Objects.TypedArrays.Transfer.offset_error
#print axioms JsProof.Objects.TypedArrays.Transfer.offset_normal
#print axioms JsProof.Objects.TypedArrays.Transfer.after_offset
#print axioms JsProof.Objects.TypedArrays.Transfer.target_live
#print axioms JsProof.Objects.TypedArrays.Transfer.bad_source
#print axioms JsProof.Objects.TypedArrays.Transfer.typed_source
#print axioms JsProof.Objects.TypedArrays.Transfer.typed_range
#print axioms JsProof.Objects.TypedArrays.Transfer.mismatch
#print axioms JsProof.Objects.TypedArrays.Transfer.length_first
#print axioms JsProof.Objects.TypedArrays.Transfer.interleaved
#print axioms JsProof.Objects.TypedArrays.Transfer.write_throws

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem unit_negative : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));assert.throws(RangeError,function(){sample.set([1],-1.23456);});assert.throws(RangeError,function(){sample.set(sample,-Infinity);});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetGate.unit_negative

theorem unit_fallback : probe "var obj1={length:{valueOf:function(){throw new Test262Error();}}};var obj2={length:{toString:function(){throw new Test262Error();}}};testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1n,2n]));assert.throws(Test262Error,function(){sample.set(obj1);});assert.throws(Test262Error,function(){sample.set(obj2,Infinity);});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetGate.unit_fallback

theorem unit_offset : probe "var obj1={valueOf:function(){throw new Test262Error();}};var obj2={toString:function(){throw new Test262Error();}};testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));assert.throws(Test262Error,function(){sample.set([],obj2);});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetGate.unit_offset

theorem unit_getter : probe "var obj={};Object.defineProperty(obj,\"length\",{get:function(){throw new Test262Error();}});testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2]));assert.throws(Test262Error,function(){sample.set(obj,Infinity);});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetGate.unit_getter

theorem unit_range : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample,src;sample=new TA(makeCtorArg(1));src=new TA(makeCtorArg(2));assert.throws(RangeError,function(){sample.set(src,0);});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetGate.unit_range

theorem unit_symbol : probe "var s=Symbol(\"1\");testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(TypeError,function(){sample.set(sample,s);});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetGate.unit_symbol

theorem unit_null : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));assert.throws(TypeError,function(){sample.set(null);});assert.throws(TypeError,function(){sample.set(undefined);});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetGate.unit_null

theorem unit_sized : probe "var obj={length:Symbol(\"1\")};testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));assert.throws(TypeError,function(){sample.set(obj);});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetGate.unit_sized

theorem unit_noRange : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));assert.throws(RangeError,function(){sample.set([1],-0.75);});assert.throws(RangeError,function(){sample.set(sample,-Infinity);});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetGate.unit_noRange

theorem unit_noWrite : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample,src;sample=new TA(makeCtorArg(3));src=new TA(makeCtorArg(2));assert.throws(RangeError,function(){sample.set(src,0);});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetGate.unit_noWrite

theorem unit_getterFirst : probe "var obj={};Object.defineProperty(obj,\"length\",{get:function(){throw new Test262Error();}});testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2]));assert.throws(Test262Error,function(){sample.set(obj,-1);});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetGate.unit_getterFirst

theorem unit_class : probe "var obj1={valueOf:function(){throw new Test262Error();}};var obj2={toString:function(){throw new Test262Error();}};testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));assert.throws(TypeError,function(){sample.set([],obj2);});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetGate.unit_class

theorem unit_unknown : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));assert.throws(RangeError,function(){sample.set([1],-1.23456);});assert.throws(RangeError,function(){sample.set(src,-Infinity);});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetGate.unit_unknown

theorem unit_mutable : probe "var obj1={valueOf:function(){throw new Test262Error();}};var obj2={toString:function(){throw new Test262Error();}};testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));assert.throws(Test262Error,function(){sample.set([],obj2);});});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetGate.unit_mutable

theorem unit_blank : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2));},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetGate.unit_blank

theorem unit_wrongHandler : probe "var obj1={length:{toString:function(){throw new Test262Error();}}};var obj2={length:{toString:function(){throw new Test262Error();}}};testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1n,2n]));assert.throws(Test262Error,function(){sample.set(obj1);});assert.throws(Test262Error,function(){sample.set(obj2,Infinity);});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetGate.unit_wrongHandler

theorem unit_symbolName : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));assert.throws(TypeError,function(){sample.set(sample,s);});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetGate.unit_symbolName
end JsProof.Test262.TypedSetGate
