import Test262TypedSort
import Test262Reflexivity

/-!
Independent controls for signed zeros, NaN, comparator purity and aliasing.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSort
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedSort.opens
#print axioms JsProof.Test262.TypedSort.filled
#print axioms JsProof.Test262.TypedSort.reorder
#print axioms JsProof.Test262.TypedSort.Reordered.stable
#print axioms JsProof.Test262.TypedSort.Completes.identity
#print axioms JsProof.Test262.TypedSort.invoke
#print axioms JsProof.Test262.TypedSort.verified
#print axioms JsProof.Test262.TypedSort.passBoth

def probe (a : Area) (s : String) := match lexAll s with
  | .ok ts => (parse a ts).any (verify a)
  | _ => false

theorem nans : probe .identity "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample;sample=new TA(makeCtorArg([NaN,4])).sort();assert.sameValue(sample[0],4);assert.sameValue(sample[1],NaN);},floatArrayConstructors,null,['immutable']);" = true := by kernel_rfl
theorem order : probe .identity "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample;sample=new TA(makeCtorArg([NaN,4])).sort();assert.sameValue(sample[0],NaN);assert.sameValue(sample[1],NaN);},floatArrayConstructors,null,['immutable']);" = false := by kernel_rfl
theorem wrongSign : probe .values "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([1,-0,2,0])).sort();assert(compareArray(sample,[0,-0,1,2]));},floatArrayConstructors,null,['immutable']);" = false := by kernel_rfl
theorem notZero : probe .identity "testWithTypedArrayConstructors(function(TA,makeCtorArg){var sample=new TA(makeCtorArg([5,2,8]));var result=sample.sort();assert.sameValue(sample,result);result=sample.sort(function(){return 7;});assert.sameValue(sample,result);},null,null,['immutable']);" = false := by kernel_rfl
theorem separate : probe .explicit "testWithBigIntTypedArrayConstructors(function(TA,makeCtorArg){let sample=new TA(makeCtorArg([3n,1n]));let explicit=sample.sort(undefined);let implicit=sample.sort();assert.compareArray(explicit,[1n,3n]);assert.compareArray(implicit,[3n,1n]);},null,null,['immutable']);" = false := by kernel_rfl



#print axioms JsProof.Test262.TypedSort.nans
#print axioms JsProof.Test262.TypedSort.order
#print axioms JsProof.Test262.TypedSort.wrongSign
#print axioms JsProof.Test262.TypedSort.notZero
#print axioms JsProof.Test262.TypedSort.separate
end JsProof.Test262.TypedSort
