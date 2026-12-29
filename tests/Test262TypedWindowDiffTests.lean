import Test262TypedWindowDiff
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowDiff
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness View)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Window (Method Request Span Bound)
open TypedArrays.Species (Arguments Produced Sufficient)
open TypedSpecies (Input original resultId sourceBuffer outputBuffer selection)
open TypedSpeciesDefault (fresh returned produced)

open TypedWindow (Row Observed output post rebase Roster roster)
open TypedArrayInstances (Getter)
open TypedArrayStates (target)
open TypedArrayFamily (projection address)
open TypedWindow (Event Memory)
open TypedArrays.Join (Joined)
open TypedWindowSizes (Length layout)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedWindowDiff.lexAll
#print axioms JsProof.Test262.TypedWindowDiff.parse
#print axioms JsProof.Test262.TypedWindowDiff.verify
#print axioms JsProof.Test262.TypedWindowDiff.lookup
#print axioms JsProof.Test262.TypedWindowDiff.stringify
#print axioms JsProof.Test262.TypedWindowDiff.coerced
#print axioms JsProof.Test262.TypedWindowDiff.fits
#print axioms JsProof.Test262.TypedWindowDiff.conveyed
#print axioms JsProof.Test262.TypedWindowDiff.checkedRows
#print axioms JsProof.Test262.TypedWindowDiff.verified
#print axioms JsProof.Test262.TypedWindowDiff.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem messages : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,2,1]));function testRes(result,expected,msg){assert(compareArray(result,expected),msg+\" (\"+result+\")\");}testRes(sample.slice(1),[2,1],\"end\");testRes(sample.subarray(-3,1),[3],\"start\");});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedWindowDiff.messages

theorem falseElement : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,2,1]));function testRes(result,expected,msg){assert(compareArray(result,expected),msg+\" (\"+result+\")\");}testRes(sample.slice(1),[2,0],\"end\");testRes(sample.subarray(-3,1),[3],\"start\");});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWindowDiff.falseElement

theorem extraInvocation : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,2,1]));function testRes(result,expected,msg){assert(compareArray(result,expected),msg+\" (\"+result.pop()+\")\");}testRes(sample.slice(1),[2,1],\"end\");testRes(sample.subarray(-3,1),[3],\"start\");});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWindowDiff.extraInvocation

theorem wrongReceiver : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,2,1]));function testRes(result,expected,msg){assert(compareArray(sample,expected),msg+\" (\"+result+\")\");}testRes(sample.slice(1),[2,1],\"end\");testRes(sample.subarray(-3,1),[3],\"start\");});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWindowDiff.wrongReceiver
end JsProof.Test262.TypedWindowDiff
