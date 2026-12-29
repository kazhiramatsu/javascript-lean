import Test262NumberRange
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberRange.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := NumberRange.lexAll s | none
  let p ← NumberRange.parse ts
  return NumberRange.check m helper p

theorem least_tie : checked .both false r#"assert.sameValue(typeof Number.MIN_VALUE,"number");assert(Number.MIN_VALUE>0);assert(Number.MIN_VALUE<1)
assert.sameValue(Number.MIN_VALUE /* units */ / 2,0);"# = some true := by kernel_rfl
theorem exact_id : checked .both false r#"assert.sameValue(typeof Number.MIN_VALUE,"number");assert(Number.MIN_VALUE>0);assert(Number.MIN_VALUE<1)
assert.sameValue(Number.MIN_VALUE /* units */ / 1,Number.MIN_VALUE);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.NumberRange.Ordinary.least_tie
#print axioms JsProof.Test262.NumberRange.Ordinary.exact_id
end JsProof.Test262.NumberRange.Ordinary
