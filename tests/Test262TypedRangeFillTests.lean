import Test262TypedRangeFill
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeFill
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
open TypedSetTables (Supply Initialized view)
open TypedSetGate (layout)

open TypedRange (bounded digit supported machine)
open TypedSetStore (Edits Edit image Applied)
open TypedColumn (lane normalize)
open DataViews (History Admits replay)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedRangeFill.lexAll
#print axioms JsProof.Test262.TypedRangeFill.parse
#print axioms JsProof.Test262.TypedRangeFill.verify
#print axioms JsProof.Test262.TypedRangeFill.written
#print axioms JsProof.Test262.TypedRangeFill.steps
#print axioms JsProof.Test262.TypedRangeFill.placed
#print axioms JsProof.Test262.TypedRangeFill.kept
#print axioms JsProof.Test262.TypedRangeFill.stored
#print axioms JsProof.Test262.TypedRangeFill.initial
#print axioms JsProof.Test262.TypedRangeFill.run_ready
#print axioms JsProof.Test262.TypedRangeFill.ready
#print axioms JsProof.Test262.TypedRangeFill.applied
#print axioms JsProof.Test262.TypedRangeFill.written_result
#print axioms JsProof.Test262.TypedRangeFill.visit
#print axioms JsProof.Test262.TypedRangeFill.verified
#print axioms JsProof.Test262.TypedRangeFill.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem dense : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){assert(compareArray(new TA(makeCtorArg([0,1,2,3])).fill(8,-3,3),[0,8,8,3]));},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeFill.dense

theorem emptyThenFull : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){assert(compareArray(new TA().fill(8n),[]));assert(compareArray(new TA(makeCtorArg([0n,0n,9n])).fill(8n),[8n,8n,8n]));},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeFill.emptyThenFull

theorem truncated : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){assert(compareArray(new TA(makeCtorArg([0,1,2])).fill(1,0,1.5),[1,1,2]));assert(compareArray(new TA(makeCtorArg([0,1,2])).fill(1,'1',null),[0,1,2]));assert(compareArray(new TA(makeCtorArg([0,0])).fill(1,NaN,undefined),[1,1]));},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeFill.truncated

theorem reversed : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){assert(compareArray(new TA(makeCtorArg([1,2,3])).fill(9,2,1),[1,2,3]));},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeFill.reversed

theorem short : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){assert(compareArray(new TA(makeCtorArg([0n,0n])).fill(2n),[2n]));},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeFill.short

theorem wrongCells : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){assert(compareArray(new TA(makeCtorArg([0,0])).fill(8,1),[8,0]));},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeFill.wrongCells

theorem badCast : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){assert(compareArray(new TA(makeCtorArg([0n,0n])).fill(1),[1n,1n]));},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeFill.badCast

theorem trailing : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){assert(compareArray(new TA(makeCtorArg([0])).fill(1),[1]));},null,null,['immutable']);throw 1;" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedRangeFill.trailing
end JsProof.Test262.TypedRangeFill
