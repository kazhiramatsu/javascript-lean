import Test262TypedWith
import Test262Reflexivity

/-!
Independent source examples and order checks for replacement.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)

set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
#print axioms JsProof.Objects.TypedArrays.Replacement.valid_iff
#print axioms JsProof.Objects.TypedArrays.Replacement.convert_iff
#print axioms JsProof.Objects.TypedArrays.Replacement.checked_iff
#print axioms JsProof.Objects.TypedArrays.Replacement.Checked.deterministic
#print axioms JsProof.Objects.TypedArrays.Replacement.offset_threw
#print axioms JsProof.Objects.TypedArrays.Replacement.value_threw
#print axioms JsProof.Objects.TypedArrays.Replacement.current
#print axioms JsProof.Objects.TypedArrays.Replacement.current_copy
#print axioms JsProof.Test262.TypedSameType.allocated
#print axioms JsProof.Test262.TypedSameType.stored
#print axioms JsProof.Test262.TypedSameType.completed
#print axioms JsProof.Test262.TypedSameType.separate
#print axioms JsProof.Test262.TypedWith.lexAll
#print axioms JsProof.Test262.TypedWith.parse
#print axioms JsProof.Test262.TypedWith.verify
#print axioms JsProof.Test262.TypedWith.Image.read
#print axioms JsProof.Test262.TypedWith.input_length
#print axioms JsProof.Test262.TypedWith.step
#print axioms JsProof.Test262.TypedWith.loop
#print axioms JsProof.Test262.TypedWith.copied
#print axioms JsProof.Test262.TypedWith.order_log
#print axioms JsProof.Test262.TypedWith.index_first
#print axioms JsProof.Test262.TypedWith.replacement_second
#print axioms JsProof.Test262.TypedWith.myError
#print axioms JsProof.Test262.TypedWith.untouched
#print axioms JsProof.Test262.TypedWith.value_first
#print axioms JsProof.Test262.TypedWith.completed
#print axioms JsProof.Test262.TypedWith.replayed
#print axioms JsProof.Test262.TypedWith.lookup
#print axioms JsProof.Test262.TypedWith.verified
#print axioms JsProof.Test262.TypedWith.passBoth

def probe (area : Area) (s : String) := match lexAll s with
  | .ok ts => (parse area ts).any (verify area)
  | _ => false

theorem values : probe .values "testWithTypedArrayConstructors((TA,makeCtorArg)=>{var arr=new TA(makeCtorArg([8,9]));assert.compareArray(arr.with(-0.8,5),[5,9]);assert.compareArray(arr.with('-1',4),[8,4]);});" = true := by kernel_rfl
theorem stale : probe .values "testWithTypedArrayConstructors((TA,makeCtorArg)=>{var arr=new TA(makeCtorArg([8,9]));assert.compareArray(arr.with(-0.8,5),[5,9]);assert.compareArray(arr.with('-1',4),[5,4]);});" = false := by kernel_rfl
theorem signed : probe .calls "testWithTypedArrayConstructors(function(TA,makeCtorArg){var ta=new TA(makeCtorArg(1));var result=ta.with(-0.4,6);assert.sameValue(result[0],6);});" = true := by kernel_rfl
theorem beforeValidation : probe .calls "function MyError(){} testWithTypedArrayConstructors(function(TA,makeCtorArg){var ta=new TA(makeCtorArg(1));var value={valueOf(){throw new MyError();}};assert.throws(MyError,function(){ta.with(9,value);});assert.throws(MyError,function(){ta.with(-5,value);});});" = true := by kernel_rfl
theorem wrongClass : probe .calls "function MyError(){} testWithTypedArrayConstructors(function(TA,makeCtorArg){var ta=new TA(makeCtorArg(1));var value={valueOf(){throw new MyError();}};assert.throws(RangeError,function(){ta.with(9,value);});assert.throws(MyError,function(){ta.with(-5,value);});});" = false := by kernel_rfl
theorem logs : verify .values ⟨.values,.order,.count 1,
    [⟨.object 3,.object 4,some [.number .posZero]⟩]⟩ = true := by kernel_rfl
theorem reordered : verify .values ⟨.values,.order,.count 1,
    [⟨.object 4,.object 3,some [.number .posZero]⟩]⟩ = false := by kernel_rfl

#print axioms JsProof.Test262.TypedWith.values
#print axioms JsProof.Test262.TypedWith.stale
#print axioms JsProof.Test262.TypedWith.signed
#print axioms JsProof.Test262.TypedWith.beforeValidation
#print axioms JsProof.Test262.TypedWith.wrongClass
#print axioms JsProof.Test262.TypedWith.logs
#print axioms JsProof.Test262.TypedWith.reordered
end JsProof.Test262.TypedWith
