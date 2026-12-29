import Test262TypedRangeReturn
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeReturn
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

open TypedCallbackLength (Shadow Installation installation)
open TypedColumn (Writes Normalized)
open TypedRange (bounded)
open TypedRangeDetach (Prepared ready active)
open DataViews (History Admits replay)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedRangeReturn.lexAll
#print axioms JsProof.Test262.TypedRangeReturn.parse
#print axioms JsProof.Test262.TypedRangeReturn.verify
#print axioms JsProof.Test262.TypedRangeReturn.values_size
#print axioms JsProof.Test262.TypedRangeReturn.chosen
#print axioms JsProof.Test262.TypedRangeReturn.old_once
#print axioms JsProof.Test262.TypedRangeReturn.big_once
#print axioms JsProof.Test262.TypedRangeReturn.one_once
#print axioms JsProof.Test262.TypedRangeReturn.repeat_normal
#print axioms JsProof.Test262.TypedRangeReturn.known
#print axioms JsProof.Test262.TypedRangeReturn.seen_pair
#print axioms JsProof.Test262.TypedRangeReturn.finish
#print axioms JsProof.Test262.TypedRangeReturn.stable
#print axioms JsProof.Test262.TypedRangeReturn.poisoned
#print axioms JsProof.Test262.TypedRangeReturn.row
#print axioms JsProof.Test262.TypedRangeReturn.verified
#print axioms JsProof.Test262.TypedRangeReturn.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem twoTargets : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample1=new TA();var result1=sample1.copyWithin(0,1);assert.sameValue(result1,sample1);var sample2=new TA(makeCtorArg([1,2]));var result2=sample2.copyWithin(0,1);assert.sameValue(result2,sample2);},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeReturn.twoTargets

theorem many : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample1=new TA();var result1=sample1.fill(1n);assert.sameValue(result1,sample1);var sample2=new TA(makeCtorArg(48));var result2=sample2.fill(2n);assert.sameValue(result2,sample2);},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeReturn.many

theorem poisonedFill : probe "Object.defineProperty(TypedArray.prototype,'length',{get:function(){throw new Test262Error();}});testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){Object.defineProperty(TA.prototype,'length',{get:function(){throw new Test262Error();}});var sample=new TA(makeCtorArg(1));Object.defineProperty(sample,'length',{get:function(){throw new Test262Error();}});assert.sameValue(sample.fill(4n,0),sample);},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeReturn.poisonedFill

theorem poisonedCopy : probe "Object.defineProperty(TypedArray.prototype,'length',{get:function(){throw new Test262Error();}});testWithTypedArrayConstructors(function(TA){Object.defineProperty(TA.prototype,'length',{get:function(){throw new Test262Error();}});var sample=new TA();Object.defineProperty(sample,'length',{get:function(){throw new Test262Error();}});assert.sameValue(sample.copyWithin(0,0),sample);},null,['passthrough']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeReturn.poisonedCopy

theorem once : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2)); var n=1;sample.fill({valueOf(){return n++;}});assert.sameValue(n,2);assert.sameValue(sample[0],1);assert.sameValue(sample[1],1);},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeReturn.once

theorem onceBig : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2)); var n=1n;sample.fill({valueOf(){return n++;}});assert.sameValue(n,2n);assert.sameValue(sample[0],1n);assert.sameValue(sample[1],1n);},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeReturn.onceBig

theorem twice : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2)); var n=1;sample.fill({valueOf(){return n++;}});assert.sameValue(n,3);assert.sameValue(sample[0],1);assert.sameValue(sample[1],1);},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeReturn.twice

theorem foreign : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample1=new TA();var result1=sample1.copyWithin(0,1);assert.sameValue(result1,sample1);var sample2=new TA(makeCtorArg([1,2]));var result2=sample2.copyWithin(0,1);assert.sameValue(result2,sample1);},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeReturn.foreign

theorem shifted : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg(2)); var n=1;sample.fill({valueOf(){return ++n;}});assert.sameValue(n,2);assert.sameValue(sample[0],1);assert.sameValue(sample[1],1);},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeReturn.shifted

theorem overlay : probe "Object.defineProperty(TypedArray.prototype,'length',{get:function(){throw new Test262Error();}});testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){Object.defineProperty(TA.prototype,'length',{get:function(){throw new Test262Error();}});var sample=new TA(makeCtorArg(1));Object.defineProperty(sample,'length',{get:function(){throw new Test262Error();}});assert.sameValue(sample.fill(4n,1),sample);},null,['passthrough']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeReturn.overlay
end JsProof.Test262.TypedRangeReturn
