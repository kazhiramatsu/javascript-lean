import Test262TypedChange
import Test262Reflexivity

/-!
Independent call, sort, result, and line-terminator controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChange
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedChange.gather
#print axioms JsProof.Test262.TypedChange.backwards
#print axioms JsProof.Test262.TypedChange.answered
#print axioms JsProof.Test262.TypedChange.invoke
#print axioms JsProof.Test262.TypedChange.verified
#print axioms JsProof.Test262.TypedChange.passBoth

def probe (s : String) := match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem reversed : probe "testWithTypedArrayConstructors(TA=>{assert.compareArray(new TA([4,9,2]).toReversed(),[2,9,4]);});" = true := by kernel_rfl
theorem descending : probe "function reverseNumericCompare(a,b){return b-a;}testWithTypedArrayConstructors(TA=>{assert.compareArray(new TA([4,7,2]).toSorted(reverseNumericCompare),[7,4,2]);});" = true := by kernel_rfl
theorem ascending : probe "testWithTypedArrayConstructors(TA=>{assert.compareArray(new TA([12,3,2]).toSorted(),[2,3,12]);});" = true := by kernel_rfl
theorem wrong : probe "testWithTypedArrayConstructors(TA=>{assert.compareArray(new TA([4,9,2]).toReversed(),[4,9,2]);});" = false := by kernel_rfl
theorem line : probe "function reverseNumericCompare(a,b){return\nb-a;}testWithTypedArrayConstructors(TA=>{assert.compareArray(new TA([4,7,2]).toSorted(reverseNumericCompare),[7,4,2]);});" = false := by kernel_rfl
theorem lexical : probe "testWithTypedArrayConstructors(TA=>{assert.compareArray(new TA([12,3,2]).toSorted(),[12,2,3]);});" = false := by kernel_rfl



#print axioms JsProof.Test262.TypedChange.reversed
#print axioms JsProof.Test262.TypedChange.descending
#print axioms JsProof.Test262.TypedChange.ascending
#print axioms JsProof.Test262.TypedChange.wrong
#print axioms JsProof.Test262.TypedChange.line
#print axioms JsProof.Test262.TypedChange.lexical
end JsProof.Test262.TypedChange
