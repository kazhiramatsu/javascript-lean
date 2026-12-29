import Test262TypedRelative
import Test262Reflexivity

/-!
Short independent controls for indexed reads and conversion order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRelative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (same)
open TypedArrays.Relative (readAt CheckedAt)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedColumn (normalize image Built ready)

set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.TypedArrays.Relative.within_iff
#print axioms JsProof.Objects.TypedArrays.Relative.frozen
#print axioms JsProof.Objects.TypedArrays.Relative.beyond
#print axioms JsProof.Objects.TypedArrays.Relative.fromEnd
#print axioms JsProof.Objects.TypedArrays.Relative.read_iff
#print axioms JsProof.Objects.TypedArrays.Relative.CheckedAt.unique
#print axioms JsProof.Objects.TypedArrays.Relative.at_empty
#print axioms JsProof.Objects.TypedArrays.Relative.at_throw
#print axioms JsProof.Test262.TypedSpan.indexed
#print axioms JsProof.Test262.TypedSpan.absent
#print axioms JsProof.Test262.TypedSpan.every
#print axioms JsProof.Test262.TypedRelative.lexAll
#print axioms JsProof.Test262.TypedRelative.parse
#print axioms JsProof.Test262.TypedRelative.verify
#print axioms JsProof.Test262.TypedRelative.literal_ok
#print axioms JsProof.Test262.TypedRelative.created
#print axioms JsProof.Test262.TypedRelative.counts
#print axioms JsProof.Test262.TypedRelative.empty
#print axioms JsProof.Test262.TypedRelative.function_numeric
#print axioms JsProof.Test262.TypedRelative.representative
#print axioms JsProof.Test262.TypedRelative.fresh_symbol
#print axioms JsProof.Test262.TypedRelative.read_matches
#print axioms JsProof.Test262.TypedRelative.calls_iff
#print axioms JsProof.Test262.TypedRelative.one_iff
#print axioms JsProof.Test262.TypedRelative.recorded
#print axioms JsProof.Test262.TypedRelative.executed
#print axioms JsProof.Test262.TypedRelative.lookup
#print axioms JsProof.Test262.TypedRelative.named
#print axioms JsProof.Test262.TypedRelative.source_read
#print axioms JsProof.Test262.TypedRelative.decoded
#print axioms JsProof.Test262.TypedRelative.prepared
#print axioms JsProof.Test262.TypedRelative.rejected
#print axioms JsProof.Test262.TypedRelative.verified
#print axioms JsProof.Test262.TypedRelative.passBoth

def probe (s : String) := match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem holes : probe "assert.sameValue(typeof TypedArray.prototype.at,\"function\");testWithTypedArrayConstructors((TA,makeCtorArg)=>{let a=new TA(makeCtorArg([3,,4]));let filler=0;if(TA.name.startsWith(\"Float\")){filler=NaN;}assert.sameValue(a.at(-2),filler);assert.sameValue(a.at(-1),4);assert.sameValue(a.at(3),undefined);});" = true := by kernel_rfl
theorem mismatch : probe "assert.sameValue(typeof TypedArray.prototype.at,\"function\");testWithTypedArrayConstructors((TA,makeCtorArg)=>{let a=new TA(makeCtorArg([3,,4]));let filler=0;if(TA.name.startsWith(\"Float\")){filler=NaN;}assert.sameValue(a.at(-1),filler);assert.sameValue(a.at(-1),4);assert.sameValue(a.at(3),undefined);});" = false := by kernel_rfl
theorem counted : probe "assert.sameValue(typeof TypedArray.prototype.at,\"function\");testWithTypedArrayConstructors((TA,makeCtorArg)=>{let valueOfCallCount=0;let index={valueOf(){valueOfCallCount++;return -1;}};let a=new TA(makeCtorArg([1,7]));assert.sameValue(a.at(index),7);assert.throws(TypeError,()=>{a.at(Symbol());});assert.sameValue(valueOfCallCount,1);});" = true := by kernel_rfl
theorem earlyReturn : probe "assert.sameValue(typeof TypedArray.prototype.at,\"function\");testWithTypedArrayConstructors((TA,makeCtorArg)=>{let valueOfCallCount=0;let index={valueOf(){valueOfCallCount++;return\n-1;}};let a=new TA(makeCtorArg([1,7]));assert.sameValue(a.at(index),7);assert.throws(TypeError,()=>{a.at(Symbol());});assert.sameValue(valueOfCallCount,1);});" = false := by kernel_rfl
theorem functions : probe "assert.sameValue(typeof TypedArray.prototype.at,\"function\");testWithTypedArrayConstructors((TA,makeCtorArg)=>{assert.sameValue(typeof TA.prototype.at,'function');let a=new TA(makeCtorArg([7]));assert.sameValue(a.at([]),7);assert.sameValue(a.at(function(){}),7);});" = true := by kernel_rfl

#print axioms JsProof.Test262.TypedRelative.holes
#print axioms JsProof.Test262.TypedRelative.mismatch
#print axioms JsProof.Test262.TypedRelative.counted
#print axioms JsProof.Test262.TypedRelative.earlyReturn
#print axioms JsProof.Test262.TypedRelative.functions
end JsProof.Test262.TypedRelative
