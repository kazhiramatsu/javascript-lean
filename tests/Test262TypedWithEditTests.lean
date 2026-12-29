import Test262TypedWithEdit
import Test262Reflexivity

/-!
The callback changes a distinct source index. Stale reads, aliasing the
output to the source, and an ASI change to the return are all rejected.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedWithEdit.TypedMutation.change
#print axioms JsProof.Test262.TypedWithEdit.invoked
#print axioms JsProof.Test262.TypedWithEdit.selected
#print axioms JsProof.Test262.TypedWithEdit.visited
#print axioms JsProof.Test262.TypedWithEdit.verified
#print axioms JsProof.Test262.TypedWithEdit.passBoth

def probe (s : String) := match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem copy : probe "testWithTypedArrayConstructors((TA,makeCtorArg)=>{var arr=new TA(makeCtorArg([1,3]));var value={valueOf(){arr[1]=5;return 6;}};assert.compareArray(arr.with(0,value),[6,5]);assert.compareArray(arr,[1,5]);},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedWithEdit.copy
theorem big : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var arr=new TA(makeCtorArg([1n,3n]));var value={valueOf(){arr[1]=5n;return 6n;}};assert.compareArray(arr.with(-2,value),[6n,5n]);assert.compareArray(arr,[1n,5n]);},null,null,['immutable']);" = true := by kernel_rfl
#print axioms JsProof.Test262.TypedWithEdit.big
theorem stale : probe "testWithTypedArrayConstructors((TA,makeCtorArg)=>{var arr=new TA(makeCtorArg([1,3]));var value={valueOf(){arr[1]=5;return 6;}};assert.compareArray(arr.with(0,value),[6,3]);assert.compareArray(arr,[1,5]);},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWithEdit.stale
theorem aliased : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var arr=new TA(makeCtorArg([1n,3n]));var value={valueOf(){arr[1]=5n;return 6n;}};assert.compareArray(arr.with(-2,value),[6n,5n]);assert.compareArray(arr,[6n,5n]);},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWithEdit.aliased
theorem line : probe "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){var arr=new TA(makeCtorArg([1n,3n]));var value={valueOf(){arr[1]=5n;return/*\n*/6n;}};assert.compareArray(arr.with(-2,value),[6n,5n]);assert.compareArray(arr,[1n,5n]);},null,null,['immutable']);" = false := by kernel_rfl
#print axioms JsProof.Test262.TypedWithEdit.line
end JsProof.Test262.TypedWithEdit
