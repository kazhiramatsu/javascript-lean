import Test262TypedRange
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRange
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

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.TypedArrays.Ranges.ascending_ok
#print axioms JsProof.Objects.TypedArrays.Ranges.descending_ok
#print axioms JsProof.Objects.TypedArrays.Ranges.placement
#print axioms JsProof.Objects.TypedArrays.Ranges.min_multiple
#print axioms JsProof.Objects.TypedArrays.Ranges.lt_both
#print axioms JsProof.Objects.TypedArrays.Ranges.before_limit
#print axioms JsProof.Objects.TypedArrays.Ranges.live_iff
#print axioms JsProof.Objects.TypedArrays.Ranges.copy_placed
#print axioms JsProof.Objects.TypedArrays.Ranges.unclipped
#print axioms JsProof.Objects.TypedArrays.Ranges.live_bounds
#print axioms JsProof.Objects.TypedArrays.Ranges.Placed.word
#print axioms JsProof.Objects.TypedArrays.Ranges.replaced
#print axioms JsProof.Objects.TypedArrays.Ranges.retained
#print axioms JsProof.Objects.TypedArrays.Ranges.read_original
#print axioms JsProof.Objects.TypedArrays.Ranges.copy_read
#print axioms JsProof.Objects.TypedArrays.Ranges.copy_separate
#print axioms JsProof.Objects.TypedArrays.Ranges.interval_iff
#print axioms JsProof.Objects.TypedArrays.Ranges.converts_iff
#print axioms JsProof.Objects.TypedArrays.Ranges.runs_iff
#print axioms JsProof.Objects.TypedArrays.Ranges.empty_copy
#print axioms JsProof.Objects.TypedArrays.Ranges.copy_lost
#print axioms JsProof.Objects.TypedArrays.Ranges.fill_lost
#print axioms JsProof.Objects.TypedArrays.Ranges.refreshed
#print axioms JsProof.Test262.TypedRange.lexAll
#print axioms JsProof.Test262.TypedRange.parse
#print axioms JsProof.Test262.TypedRange.verify
#print axioms JsProof.Test262.TypedRange.copy_lookup
#print axioms JsProof.Test262.TypedRange.fill_lookup
#print axioms JsProof.Test262.TypedRange.object_number
#print axioms JsProof.Test262.TypedRange.object_primitive
#print axioms JsProof.Test262.TypedRange.bounded_value
#print axioms JsProof.Test262.TypedRange.digit
#print axioms JsProof.Test262.TypedRange.stock
#print axioms JsProof.Test262.TypedRange.coordinates_read
#print axioms JsProof.Test262.TypedRange.indexed
#print axioms JsProof.Test262.TypedRange.copied
#print axioms JsProof.Test262.TypedRange.successful
#print axioms JsProof.Test262.TypedRange.sequence
#print axioms JsProof.Test262.TypedRange.roster
#print axioms JsProof.Test262.TypedRange.verified
#print axioms JsProof.Test262.TypedRange.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem descendingAlias : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){assert(compareArray(new TA(makeCtorArg([1,2,3,4])).copyWithin(1,0),[1,1,2,3]), \"alias\");},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRange.descendingAlias

theorem ascendingAlias : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){assert(compareArray(new TA(makeCtorArg([1n,2n,3n,4n])).copyWithin(0,1,undefined),[2n,3n,4n,4n]));},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRange.ascendingAlias

theorem mixed : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){assert(compareArray(new TA(makeCtorArg([0,1,2,3])).copyWithin({},1),[1,2,3,3]));assert(compareArray(new TA(makeCtorArg([0,1,2,3])).copyWithin(1,0,-2.5),[0,0,1,3]));assert(compareArray(new TA(makeCtorArg([0,1,2,3])).copyWithin(1,0,'-2'),[0,0,1,3]));},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRange.mixed

theorem zeroLength : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){assert(compareArray(new TA(makeCtorArg([])).copyWithin(NaN,true,Infinity),[]));},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRange.zeroLength

theorem overwritten : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){assert(compareArray(new TA(makeCtorArg([1,2,3,4])).copyWithin(1,0),[1,1,1,1]));},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRange.overwritten

theorem wrongLength : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){assert(compareArray(new TA(makeCtorArg([0,1])).copyWithin(0,1),[1]));},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRange.wrongLength

theorem mixedFamily : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){assert(compareArray(new TA(makeCtorArg([0n,1n])).copyWithin(0,1),[1n,1n]));},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRange.mixedFamily

theorem unmodeled : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){assert(compareArray(new TA(makeCtorArg([1,2])).copyWithin(0,side()),[1,2]));},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRange.unmodeled

theorem tail : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){assert(compareArray(new TA(makeCtorArg([0])).copyWithin(0,0),[0]));},null,null,['immutable']);throw 1;" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRange.tail
end JsProof.Test262.TypedRange
