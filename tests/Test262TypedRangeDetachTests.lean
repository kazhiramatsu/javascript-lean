import Test262TypedRangeDetach
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeDetach
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot exactCell)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Ranges (Request Plan Ops Runs prepare live original)
open TypedSetGate (isBig)
open ArrayRange (Copy)

open TypedRange (operations Lookup method filler copy_lookup fill_lookup Roster roster)
open TypedArraySetup (tracks plan perform maximum selected_mutable Detached)
open TypedArrays (Capacity validate)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Arrays.DenseFill.resized
#print axioms JsProof.Objects.Arrays.DenseFill.zero
#print axioms JsProof.Objects.Arrays.DenseFill.Prefix.step
#print axioms JsProof.Objects.Arrays.DenseFill.Prefix.next
#print axioms JsProof.Objects.Arrays.DenseFill.built
#print axioms JsProof.Objects.Arrays.DenseFill.each
#print axioms JsProof.Objects.Arrays.DenseFill.complete
#print axioms JsProof.Test262.TypedRangeDetach.lexAll
#print axioms JsProof.Test262.TypedRangeDetach.parse
#print axioms JsProof.Test262.TypedRangeDetach.verify
#print axioms JsProof.Test262.TypedRangeDetach.ready
#print axioms JsProof.Test262.TypedRangeDetach.dense
#print axioms JsProof.Test262.TypedRangeDetach.exact
#print axioms JsProof.Test262.TypedRangeDetach.repeat_exact
#print axioms JsProof.Test262.TypedRangeDetach.initialized
#print axioms JsProof.Test262.TypedRangeDetach.reparented
#print axioms JsProof.Test262.TypedRangeDetach.same_state
#print axioms JsProof.Test262.TypedRangeDetach.represented
#print axioms JsProof.Test262.TypedRangeDetach.hook_result
#print axioms JsProof.Test262.TypedRangeDetach.after_hook
#print axioms JsProof.Test262.TypedRangeDetach.no_plan
#print axioms JsProof.Test262.TypedRangeDetach.reached_iff
#print axioms JsProof.Test262.TypedRangeDetach.verified
#print axioms JsProof.Test262.TypedRangeDetach.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem copyShrink : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var ta; var array=[];function detachAndReturnIndex(){ $DETACHBUFFER(ta.buffer); return 3; }array.length=4;array.fill(3,0);ta=new TA(makeCtorArg(array));assert.throws(TypeError,function(){ta.copyWithin(0,1,{valueOf:detachAndReturnIndex});},'guard');},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeDetach.copyShrink

theorem copyChange : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var ta; var array=[];function detachAndReturnIndex(){ $DETACHBUFFER(ta.buffer); Object.setPrototypeOf(ta,array); return 6; }array.length=10800;array.fill(3,0);ta=new TA(makeCtorArg(array));assert.throws(TypeError,function(){ta.copyWithin(0,5,{valueOf:detachAndReturnIndex});},'guard');},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeDetach.copyChange

theorem earlyCopy : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var ta; var array=[];function detachAndReturnIndex(){ $DETACHBUFFER(ta.buffer); return 0; }array.length=4;array.fill(3,0);ta=new TA(makeCtorArg(array));assert.throws(TypeError,function(){ta.copyWithin(1,{valueOf:detachAndReturnIndex},2);},'guard');},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeDetach.earlyCopy

theorem copyNothing : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var ta; var array=[];function detachAndReturnIndex(){ $DETACHBUFFER(ta.buffer); return 2; }array.length=4;array.fill(3,0);ta=new TA(makeCtorArg(array));assert.throws(TypeError,function(){ta.copyWithin(0,2,{valueOf:detachAndReturnIndex});},'guard');},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeDetach.copyNothing

theorem touchEmpty : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(4));function detachAndReturnIndex(){ $DETACHBUFFER(sample.buffer); return 5; }assert.throws(TypeError,function(){sample.fill(0x77,{valueOf:detachAndReturnIndex},0);},'guard');},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeDetach.touchEmpty

theorem valueFirst : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(4));function detachAndReturnIndex(){ $DETACHBUFFER(sample.buffer); return 0x77; }assert.throws(TypeError,function(){sample.fill({valueOf:detachAndReturnIndex},1,1);},'guard');},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeDetach.valueFirst

theorem omitDetach : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(4));function detachAndReturnIndex(){ $DETACHBUFFER(sample.buffer); return 4; }assert.throws(TypeError,function(){sample.fill(0,1,2);},'guard');},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeDetach.omitDetach

theorem extraCalls : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(4));function detachAndReturnIndex(){ $DETACHBUFFER(sample.buffer); return 4; }assert.throws(TypeError,function(){sample.fill({valueOf:detachAndReturnIndex},{valueOf:detachAndReturnIndex},0);},'guard');},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeDetach.extraCalls

theorem changedTarget : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var ta; var array=[];function detachAndReturnIndex(){ $DETACHBUFFER(ta.buffer); Object.setPrototypeOf(array,ta); return 3; }array.length=4;array.fill(3,0);ta=new TA(makeCtorArg(array));assert.throws(TypeError,function(){ta.copyWithin(0,0,{valueOf:detachAndReturnIndex});},'guard');},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeDetach.changedTarget
end JsProof.Test262.TypedRangeDetach
