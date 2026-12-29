import Test262TypedWindowSizes
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindowSizes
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
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.TypedWindowSizes.lexAll
#print axioms JsProof.Test262.TypedWindowSizes.parse
#print axioms JsProof.Test262.TypedWindowSizes.verify
#print axioms JsProof.Test262.TypedWindowSizes.length
#print axioms JsProof.Test262.TypedWindowSizes.absent
#print axioms JsProof.Test262.TypedWindowSizes.strengthen
#print axioms JsProof.Test262.TypedWindowSizes.extend
#print axioms JsProof.Test262.TypedWindowSizes.refineRoster
#print axioms JsProof.Test262.TypedWindowSizes.verified
#print axioms JsProof.Test262.TypedWindowSizes.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem emptyCases : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2]));function testRes(result,msg){assert.sameValue(result.length,0,msg);assert.sameValue(result.hasOwnProperty(0),false,msg+\"empty\");}testRes(sample.slice(2),\"right\");testRes(sample.subarray(-1,0),\"reversed\");});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedWindowSizes.emptyCases

theorem sameCase : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([11n,22n]));function testRes(result,msg){assert.sameValue(result.length,2,msg);assert.sameValue(result[0],11n,msg+\"one\");assert.sameValue(result[1],22n,msg+\"two\");}testRes(sample.subarray(-3),\"all\");});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedWindowSizes.sameCase

theorem wrongProperty : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2]));function testRes(result,msg){assert.sameValue(result.length,0,msg);assert.sameValue(result.hasOwnProperty(0),true,msg+\"empty\");}testRes(sample.slice(2),\"right\");testRes(sample.subarray(-1,0),\"reversed\");});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWindowSizes.wrongProperty

theorem missingBoundary : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2]));function testRes(result,msg){assert.sameValue(result.length,0,msg);assert.sameValue(result.hasOwnProperty(0),false,msg+\"empty\");}testRes(sample.slice(1),\"right\");testRes(sample.subarray(-1,0),\"reversed\");});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWindowSizes.missingBoundary

theorem indexGap : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([11n,22n]));function testRes(result,msg){assert.sameValue(result.length,2,msg);assert.sameValue(result[0],11n,msg+\"one\");assert.sameValue(result[2],22n,msg+\"two\");}testRes(sample.subarray(-3),\"all\");});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWindowSizes.indexGap

theorem wrongLeaf : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([11n,22n]));function testRes(result,msg){assert.sameValue(result.length,2,msg);assert.sameValue(result[0],11n,msg+\"one\");assert.sameValue(result[1],23n,msg+\"two\");}testRes(sample.subarray(-3),\"all\");});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWindowSizes.wrongLeaf
end JsProof.Test262.TypedWindowSizes
