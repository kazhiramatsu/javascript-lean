import Test262TypedWindow
import Test262Reflexivity

/-!
Ordered checks, preserved state on failure and parser controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWindow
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

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.TypedArrays.Window.converted_iff
#print axioms JsProof.Objects.TypedArrays.Window.prepared_iff
#print axioms JsProof.Objects.TypedArrays.Window.invalid_slice
#print axioms JsProof.Objects.TypedArrays.Window.invalid_subarray
#print axioms JsProof.Objects.TypedArrays.Window.ordinary_length
#print axioms JsProof.Objects.TypedArrays.Window.numeric_limit
#print axioms JsProof.Objects.TypedArrays.Window.end_bound
#print axioms JsProof.Objects.TypedArrays.Window.bound
#print axioms JsProof.Objects.TypedArrays.Window.bounded
#print axioms JsProof.Objects.TypedArrays.Window.Bound.total
#print axioms JsProof.Objects.TypedArrays.Window.Bound.atIndex
#print axioms JsProof.Objects.TypedArrays.Window.Bound.endOffset
#print axioms JsProof.Objects.TypedArrays.Window.Bound.alias_length
#print axioms JsProof.Objects.TypedArrays.Window.ascending_moved
#print axioms JsProof.Objects.TypedArrays.Window.Copied.moved
#print axioms JsProof.Objects.TypedArrays.Window.Copied.preserves
#print axioms JsProof.Objects.TypedArrays.Window.Copied.bits
#print axioms JsProof.Objects.TypedArrays.Window.aliased
#print axioms JsProof.Objects.TypedArrays.Window.convert_fixed
#print axioms JsProof.Test262.TypedWindow.lexAll
#print axioms JsProof.Test262.TypedWindow.parse
#print axioms JsProof.Test262.TypedWindow.verify
#print axioms JsProof.Test262.TypedWindow.evaluated
#print axioms JsProof.Test262.TypedWindow.object_cast
#print axioms JsProof.Test262.TypedWindow.throw_first
#print axioms JsProof.Test262.TypedWindow.throw_second
#print axioms JsProof.Test262.TypedWindow.extent
#print axioms JsProof.Test262.TypedWindow.constructed
#print axioms JsProof.Test262.TypedWindow.copied
#print axioms JsProof.Test262.TypedWindow.stable
#print axioms JsProof.Test262.TypedWindow.shifted
#print axioms JsProof.Test262.TypedWindow.seen
#print axioms JsProof.Test262.TypedWindow.contents
#print axioms JsProof.Test262.TypedWindow.moved
#print axioms JsProof.Test262.TypedWindow.successful
#print axioms JsProof.Test262.TypedWindow.mutableOnly
#print axioms JsProof.Test262.TypedWindow.roster
#print axioms JsProof.Test262.TypedWindow.verified
#print axioms JsProof.Test262.TypedWindow.passBoth

def probe (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem zeroOffset : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2]));assert(compareArray(sample.slice(-0),[1,2]),\"clone\");assert(compareArray(sample.subarray(-Infinity,1.5),[1]),\"share\");});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedWindow.zeroOffset

theorem viewObject : probe "var obj={valueOf:function(){return 1;}};testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2n,3n]));assert(compareArray(sample.subarray(obj),[3n]),\"value\");});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedWindow.viewObject

theorem shiftString : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2,3]));assert(compareArray(sample.slice(0,\"3\"),[1,2,3]),\"length\");});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedWindow.shiftString

theorem wrongLimit : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2]));assert(compareArray(sample.slice(0,-0),[1,2]),\"bad\");});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWindow.wrongLimit

theorem wrongCell : probe "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,2]));assert(compareArray(sample.subarray(1),[1]),\"bad\");});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWindow.wrongCell

theorem missingEffect : probe "var obj={valueOf:function(){return 1;}};testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2n,3n]));assert(compareArray(sample.subarray(obj),[3n]),\"value\");sample[0]=2n;});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWindow.missingEffect
end JsProof.Test262.TypedWindow
