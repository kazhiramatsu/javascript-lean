import Test262TypedSearchNaN
import Test262Reflexivity

/-!
No coercion in the search and permission to choose different NaN encodings while writing.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSearchNaN
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open ArraySearch (Method Window Offset)
open TypedArrays.Search (Backing Input SnapshotOf observe run Invoked)
open TypedArrayIndex (Valid Classified route has fetch)
open TypedCtorNew (Made Source)

open TypedSearch (Call Queries)
open DataViews (Encoding History Admits)
open TypedColumn (normalize image Built ready)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSearchNaN.lexAll
#print axioms JsProof.Test262.TypedSearchNaN.parse
#print axioms JsProof.Test262.TypedSearchNaN.verify
#print axioms JsProof.Test262.TypedSearchNaN.member
#print axioms JsProof.Test262.TypedSearchNaN.grouped
#print axioms JsProof.Test262.TypedSearchNaN.checked
#print axioms JsProof.Test262.TypedSearchNaN.ordered
#print axioms JsProof.Test262.TypedSearchNaN.verified
#print axioms JsProof.Test262.TypedSearchNaN.passBoth
#print axioms JsProof.Test262.TypedColumn.lane
#print axioms JsProof.Test262.TypedColumn.normalize
#print axioms JsProof.Test262.TypedColumn.lane_iff
#print axioms JsProof.Test262.TypedColumn.Converts.unique
#print axioms JsProof.Test262.TypedColumn.normalize_iff
#print axioms JsProof.Test262.TypedColumn.Normalized.length
#print axioms JsProof.Test262.TypedColumn.Normalized.nth
#print axioms JsProof.Test262.TypedColumn.Normalized.written
#print axioms JsProof.Test262.TypedColumn.Writes.normalized
#print axioms JsProof.Test262.TypedColumn.Writes.valid
#print axioms JsProof.Test262.TypedColumn.Writes.admits
#print axioms JsProof.Test262.TypedColumn.Writes.earlier
#print axioms JsProof.Test262.TypedColumn.Writes.extends
#print axioms JsProof.Test262.TypedColumn.Writes.read
#print axioms JsProof.Test262.TypedColumn.built
#print axioms JsProof.Test262.TypedColumn.Built.normalized
#print axioms JsProof.Test262.TypedColumn.Built.sizeOf
#print axioms JsProof.Test262.TypedColumn.Built.admits
#print axioms JsProof.Test262.TypedColumn.Built.read
#print axioms JsProof.Test262.TypedColumn.Built.invariant

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem twoBatches : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,undefined,NaN,0]));assert.sameValue(sample.includes([3]),false);assert.sameValue(sample.includes(3.0),true);assert.sameValue(sample.includes(-0),true);assert.sameValue(sample.includes(undefined),false);assert.sameValue(sample.includes(3n),false);});testWithTypedArrayConstructors(function(FloatArray,makeCtorArg){var sample=new FloatArray(makeCtorArg([NaN,4,undefined]));assert.sameValue(sample.includes(NaN),true);assert.sameValue(sample.indexOf(NaN),-1);},floatArrayConstructors);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSearchNaN.twoBatches

theorem forward : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,0,undefined]));assert.sameValue(sample.indexOf(-0),1);assert.sameValue(sample.indexOf(NaN),-1);assert.sameValue(sample.indexOf(3.0),0);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSearchNaN.forward

theorem reverse : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([undefined,NaN,-0,1]));assert.sameValue(sample.lastIndexOf(0),2);assert.sameValue(sample.lastIndexOf(NaN),-1);});" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedSearchNaN.reverse

theorem falseAcrossRoster : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,undefined]));assert.sameValue(sample.includes(NaN),true);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSearchNaN.falseAcrossRoster

theorem noBigInt : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3n,4]));assert.sameValue(sample.indexOf(4),1);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSearchNaN.noBigInt

theorem strictIsDifferent : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,undefined,NaN,0]));assert.sameValue(sample.includes([3]),false);assert.sameValue(sample.includes(3.0),true);assert.sameValue(sample.includes(-0),true);assert.sameValue(sample.includes(undefined),false);assert.sameValue(sample.includes(3n),false);});testWithTypedArrayConstructors(function(FloatArray,makeCtorArg){var sample=new FloatArray(makeCtorArg([NaN,4,undefined]));assert.sameValue(sample.includes(NaN),true);assert.sameValue(sample.indexOf(NaN),0);},floatArrayConstructors);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSearchNaN.strictIsDifferent

theorem rejectModifiedHelper : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([3,undefined,NaN,0]));assert.sameValue(sample.includes([3]),false);assert.sameValue(sample.includes(3.0),true);assert.sameValue(sample.includes(-0),true);assert.sameValue(sample.includes(undefined),false);assert.sameValue(sample.includes(3n),false);});testWithTypedArrayConstructors(function(FloatArray,makeCtorArg){var sample=new FloatArray(makeCtorArg([NaN,4,undefined]));assert.sameValue(sample.includes(NaN),true);assert.sameValue(sample.indexOf(NaN),-1);},typedArrayConstructors);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSearchNaN.rejectModifiedHelper

theorem strictNoCoercion : sample "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([2,3]));assert.sameValue(sample.indexOf(\"3\"),1);});" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedSearchNaN.strictNoCoercion
end JsProof.Test262.TypedSearchNaN
