import Test262Reflexivity
import Test262IntlSegmentIndex

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlSegmentIndex.Checks
open Objects Values



open GeneratorMeta (ascii num str)

example : verify ⟨ascii "other",.outside⟩ = true := by kernel_rfl
example : verify ⟨[0xd810,0xdfff],.throws⟩ = true := by kernel_rfl
example : check .outside 5 (str "-0.9") = false := by kernel_rfl
example : check .outside 5 (str "-1.1") = true := by kernel_rfl
example : check .throws 1 (.primitive (.big 0)) = true := by kernel_rfl
example : check .throws 1 (.primitive (.number .posInfinity)) = false := by kernel_rfl
example : check .outside 4 (num 3) = false := by kernel_rfl
example : check .outside 4 (num 4) = true := by kernel_rfl
example : check .outside 0 (str "NaN") = true := by kernel_rfl
example : check .outside 1 (str "NaN") = false := by kernel_rfl

def accepts (x : Index) (s : String) : Bool := Id.run do
  let .ok ts := lexAll s | return false
  let some [] := Read.index x ts | return false
  return true

example : accepts .nextTenth "input.length + 0.1" = true := by kernel_rfl
example : accepts .nextTenth "input.length + 0.2" = false := by kernel_rfl
example : accepts (.literal (-1)) "- 1n" = true := by kernel_rfl
example : accepts (.literal (-1)) "-1 n" = false := by kernel_rfl
example : accepts (.literal (-1)) "-2n" = false := by kernel_rfl
example : accepts .ordinaryNumber "{valueOf(){return\n input.length;}}" = false := by kernel_rfl
example : accepts .exotic "{[Symbol.toPrimitive](){return -1;}}" = true := by kernel_rfl

#print axioms JsProof.Test262.IntlSegmentIndex.passBoth
#print axioms JsProof.Test262.IntlSegmentIndex.exact
#print axioms JsProof.Test262.IntlSegmentIndex.pairs
end JsProof.Test262.IntlSegmentIndex.Checks
