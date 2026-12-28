import Test262TypedSetContent
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetContent
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
open TypedSetCopy (Pair fresh prefixView merge Contents overlay)
open TypedArrayIndex (Filled exactCell converted)
open TypedArrayResize (format)
open TypedArrays.Transfer (Ops typed_success)
open TypedArrays.Species (big)
open TypedSetTables (Initialized transferred Transferred)
open TypedArrays.Transfer (offset_normal target_live typed_source mismatch)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSetContent.lexAll
#print axioms JsProof.Test262.TypedSetContent.parse
#print axioms JsProof.Test262.TypedSetContent.verify
#print axioms JsProof.Test262.TypedSetContent.mismatch_unchanged
#print axioms JsProof.Test262.TypedSetContent.observed
#print axioms JsProof.Test262.TypedSetContent.mutableOnly
#print axioms JsProof.Test262.TypedSetContent.supplied
#print axioms JsProof.Test262.TypedSetContent.larger
#print axioms JsProof.Test262.TypedSetContent.compatible
#print axioms JsProof.Test262.TypedSetContent.input
#print axioms JsProof.Test262.TypedSetContent.one
#print axioms JsProof.Test262.TypedSetContent.roster
#print axioms JsProof.Test262.TypedSetContent.verified
#print axioms JsProof.Test262.TypedSetContent.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem success : probe "var srcTypedArray;var targetTypedArray;var testValue=9n;testWithBigIntTypedArrayConstructors(function(BTA1,makeCtorArg){srcTypedArray=new BTA1(makeCtorArg([testValue]));testWithBigIntTypedArrayConstructors(function(BTA2,makeCtorArg){targetTypedArray=new BTA2(1);targetTypedArray.set(srcTypedArray);assert.sameValue(targetTypedArray[0],testValue,\"same\")});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetContent.success

theorem from_number : probe "var bigTypedArray;var littleTypedArray;testWithTypedArrayConstructors(function(TA,makeCtorArg){littleTypedArray=new TA(makeCtorArg([5]));testWithBigIntTypedArrayConstructors(function(BTA,makeCtorArg){bigTypedArray=new BTA(makeCtorArg(1));assert.throws(TypeError,function(){bigTypedArray.set(littleTypedArray);});});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetContent.from_number

theorem to_number : probe "var bigTypedArray;var littleTypedArray;testWithBigIntTypedArrayConstructors(function(BTA,makeCtorArg){bigTypedArray=new BTA(makeCtorArg([2n]));testWithTypedArrayConstructors(function(TA,makeCtorArg){littleTypedArray=new TA(1);assert.throws(TypeError,function(){littleTypedArray.set(bigTypedArray);});});},null,null,[\"immutable\"]);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSetContent.to_number

theorem lost_sign : probe "var srcTypedArray;var targetTypedArray;var testValue=-1n;testWithBigIntTypedArrayConstructors(function(BTA1,makeCtorArg){srcTypedArray=new BTA1(makeCtorArg([testValue]));testWithBigIntTypedArrayConstructors(function(BTA2,makeCtorArg){targetTypedArray=new BTA2(1);targetTypedArray.set(srcTypedArray);assert.sameValue(targetTypedArray[0],testValue,\"same\")});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetContent.lost_sign

theorem lost_width : probe "var srcTypedArray;var targetTypedArray;var testValue=9223372036854775808n;testWithBigIntTypedArrayConstructors(function(BTA1,makeCtorArg){srcTypedArray=new BTA1(makeCtorArg([testValue]));testWithBigIntTypedArrayConstructors(function(BTA2,makeCtorArg){targetTypedArray=new BTA2(1);targetTypedArray.set(srcTypedArray);assert.sameValue(targetTypedArray[0],testValue,\"same\")});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetContent.lost_width

theorem same_target : probe "var bigTypedArray;var littleTypedArray;testWithBigIntTypedArrayConstructors(function(BTA,makeCtorArg){bigTypedArray=new BTA(makeCtorArg([2n]));testWithTypedArrayConstructors(function(TA,makeCtorArg){littleTypedArray=new TA(1);assert.throws(TypeError,function(){littleTypedArray.set(littleTypedArray);});});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetContent.same_target

theorem wrong_status : probe "var bigTypedArray;var littleTypedArray;testWithTypedArrayConstructors(function(TA,makeCtorArg){littleTypedArray=new TA(makeCtorArg([5]));testWithBigIntTypedArrayConstructors(function(BTA,makeCtorArg){bigTypedArray=new BTA(makeCtorArg(1));assert.throws(RangeError,function(){bigTypedArray.set(littleTypedArray);});});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetContent.wrong_status

theorem wrong_bound : probe "var bigTypedArray;var littleTypedArray;testWithBigIntTypedArrayConstructors(function(BTA,makeCtorArg){bigTypedArray=new BTA(makeCtorArg([2n]));testWithTypedArrayConstructors(function(TA,makeCtorArg){littleTypedArray=new TA(0);assert.throws(TypeError,function(){littleTypedArray.set(bigTypedArray);});});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetContent.wrong_bound

theorem mutated_target : probe "var bigTypedArray;var littleTypedArray;testWithTypedArrayConstructors(function(TA,makeCtorArg){littleTypedArray=new TA(makeCtorArg([5]));testWithBigIntTypedArrayConstructors(function(BTA,makeCtorArg){bigTypedArray=new BTA(makeCtorArg(1));bigTypedArray[0]=1n;assert.throws(TypeError,function(){bigTypedArray.set(littleTypedArray);});});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetContent.mutated_target

theorem wrong_outer : probe "var bigTypedArray;var littleTypedArray;testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){littleTypedArray=new TA(makeCtorArg([5]));testWithBigIntTypedArrayConstructors(function(BTA,makeCtorArg){bigTypedArray=new BTA(makeCtorArg(1));assert.throws(TypeError,function(){bigTypedArray.set(littleTypedArray);});});},null,null,[\"immutable\"]);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSetContent.wrong_outer
end JsProof.Test262.TypedSetContent
