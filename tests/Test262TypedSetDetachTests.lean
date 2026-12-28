import Test262TypedSetDetach
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetDetach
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
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)

open TypedSetGate (Origin Claim Call sample secondary layout isBig Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSetDetach.lexAll
#print axioms JsProof.Test262.TypedSetDetach.parse
#print axioms JsProof.Test262.TypedSetDetach.verify
#print axioms JsProof.Test262.TypedSetDetach.after_valueOf
#print axioms JsProof.Test262.TypedSetDetach.converted
#print axioms JsProof.Test262.TypedSetDetach.forbidden_access
#print axioms JsProof.Test262.TypedSetDetach.prepared
#print axioms JsProof.Test262.TypedSetDetach.realized
#print axioms JsProof.Test262.TypedSetDetach.executed
#print axioms JsProof.Test262.TypedSetDetach.verified
#print axioms JsProof.Test262.TypedSetDetach.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem empty_direct : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA();var target=new TA(makeCtorArg(4));var calledOffset=0;var obj={valueOf:function(){$DETACHBUFFER(target.buffer);calledOffset+=1;}};assert.throws(TypeError,function(){sample.set(target,obj);},\"exception class\");assert.sameValue(calledOffset,1);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetDetach.empty_direct

theorem target_before_range : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));var src=new TA(makeCtorArg(4));var calledOffset=0;var obj={valueOf:function(){$DETACHBUFFER(sample.buffer);calledOffset+=1;}};assert.throws(TypeError,function(){sample.set(src,obj);},\"exception class\");assert.sameValue(calledOffset,1);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetDetach.target_before_range

theorem array_before_range : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));var calledOffset=0;var obj={valueOf:function(){$DETACHBUFFER(sample.buffer);calledOffset+=1;}};assert.throws(TypeError,function(){sample.set([true,1],obj);},\"exception class\");assert.sameValue(calledOffset,1);},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetDetach.array_before_range

theorem second_ignored : probe "var obj={};Object.defineProperty(obj,\"length\",{get:function(){throw new Test262Error();}});testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));$DETACHBUFFER(sample.buffer);assert.throws(TypeError,function(){sample.set([22,23]);},\"exception class\");assert.throws(TypeError,function(){sample.set(obj);},\"exception class\");},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetDetach.second_ignored

theorem source_count : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA();var target=new TA(makeCtorArg(4));var calledOffset=0;var obj={valueOf:function(){$DETACHBUFFER(target.buffer);calledOffset+=1;}};assert.throws(TypeError,function(){sample.set(target,obj);},\"exception class\");assert.sameValue(calledOffset,2);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetDetach.source_count

theorem target_side : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));var src=new TA(makeCtorArg(4));var calledOffset=0;var obj={valueOf:function(){$DETACHBUFFER(src.buffer);calledOffset+=1;}};assert.throws(TypeError,function(){sample.set(src,obj);},\"exception class\");assert.sameValue(calledOffset,1);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetDetach.target_side

theorem missing_operand : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(0));var calledOffset=0;var obj={valueOf:function(){$DETACHBUFFER(sample.buffer);calledOffset+=1;}};assert.throws(TypeError,function(){sample.set([true,1]);},\"exception class\");assert.sameValue(calledOffset,1);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetDetach.missing_operand

theorem wrong_class : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(1));var src=new TA(makeCtorArg(4));var calledOffset=0;var obj={valueOf:function(){$DETACHBUFFER(sample.buffer);calledOffset+=1;}};assert.throws(RangeError,function(){sample.set(src,obj);},\"exception class\");assert.sameValue(calledOffset,1);},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetDetach.wrong_class

theorem first_mutation : probe "var obj={};Object.defineProperty(obj,\"length\",{get:function(){throw new Test262Error();}});testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));$DETACHBUFFER(sample.buffer);assert.throws(TypeError,function(){sample.set([22,23],-1);},\"exception class\");assert.throws(TypeError,function(){sample.set(obj);},\"exception class\");},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetDetach.first_mutation

theorem second_changes : probe "var obj={};Object.defineProperty(obj,\"length\",{get:function(){throw new Test262Error();}});testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));$DETACHBUFFER(sample.buffer);assert.throws(TypeError,function(){sample.set([22,23]);},\"exception class\");assert.throws(TypeError,function(){sample.set(obj.length);},\"exception class\");},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetDetach.second_changes

theorem duplicate_detach : probe "var obj={};Object.defineProperty(obj,\"length\",{get:function(){throw new Test262Error();}});testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(3));$DETACHBUFFER(sample.buffer);$DETACHBUFFER(sample.buffer);assert.throws(TypeError,function(){sample.set([22,23]);},\"exception class\");assert.throws(TypeError,function(){sample.set(obj);},\"exception class\");},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetDetach.duplicate_detach
end JsProof.Test262.TypedSetDetach
