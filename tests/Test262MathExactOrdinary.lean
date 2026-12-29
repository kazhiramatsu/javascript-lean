import Test262MathExact
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.MathExact.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := MathExact.lexAll s | none
  let c ← MathExact.parse ts
  return MathExact.check c

theorem negative_tie : checked r#"var z = -0.5; assert.sameValue(1/Math.round(z), -Infinity);"# = some true := by kernel_rfl
theorem both_zeros : checked r#"assert.sameValue(Math.max(-0, 0), 0); assert.sameValue(Math.min(+0, -0), -0);"# = some true := by kernel_rfl
theorem infinity_wins : checked r#"assert.sameValue(Math.hypot(NaN, -Infinity, undefined), Infinity);"# = some true := by kernel_rfl
theorem negative_tiny : checked r#"assert.sameValue(Math.floor(-Number.MIN_VALUE), -1);"# = some true := by kernel_rfl
theorem cast_first : checked r#"assert.sameValue(Math.min('2', false, 5), +0);"# = some true := by kernel_rfl
theorem half_even : checked r#"assert.sameValue(Math.f16round(1.00048828125),1);"# = some true := by kernel_rfl
theorem atan2_limit : checked r#"assert.sameValue(Math.atan2(-17, Infinity), -0);"# = some true := by kernel_rfl
theorem wrap_word : checked r#"assert.sameValue(Math.imul(4294967295,3), -3);"# = some true := by kernel_rfl
theorem missing_operand : checked r#"assert.sameValue(Math.clz32(), 32);"# = some true := by kernel_rfl
theorem grouping : checked r#"assert.sameValue(Math.abs(1-2*3), 5);"# = some true := by kernel_rfl
theorem domain : checked r#"assert.sameValue(Math.log1p(-1), -Infinity);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.MathExact.Ordinary.negative_tie
#print axioms JsProof.Test262.MathExact.Ordinary.both_zeros
#print axioms JsProof.Test262.MathExact.Ordinary.infinity_wins
#print axioms JsProof.Test262.MathExact.Ordinary.negative_tiny
#print axioms JsProof.Test262.MathExact.Ordinary.cast_first
#print axioms JsProof.Test262.MathExact.Ordinary.half_even
#print axioms JsProof.Test262.MathExact.Ordinary.atan2_limit
#print axioms JsProof.Test262.MathExact.Ordinary.wrap_word
#print axioms JsProof.Test262.MathExact.Ordinary.missing_operand
#print axioms JsProof.Test262.MathExact.Ordinary.grouping
#print axioms JsProof.Test262.MathExact.Ordinary.domain

end JsProof.Test262.MathExact.Ordinary
