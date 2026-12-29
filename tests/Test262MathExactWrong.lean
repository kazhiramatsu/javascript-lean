import Test262MathExact
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.MathExact.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := MathExact.lexAll s | none
  let c ← MathExact.parse ts
  return MathExact.check c

theorem zero_sign : checked r#"assert.sameValue(Math.trunc(-0.25), +0);"# = some false := by kernel_rfl
theorem nan_overrides : checked r#"assert.sameValue(Math.hypot(Infinity, NaN), NaN);"# = some false := by kernel_rfl
theorem tie_away : checked r#"assert.sameValue(Math.round(-1.5), -2);"# = some false := by kernel_rfl
theorem no_wrap : checked r#"assert.sameValue(Math.imul(4294967295,2), 8589934590);"# = some false := by kernel_rfl
theorem wrong_limit : checked r#"assert.sameValue(Math.atan2(4, Infinity), -0);"# = some false := by kernel_rfl
theorem not_cast : checked r#"assert.sameValue(Math.max('2',false), '2');"# = some false := by kernel_rfl
theorem first_wrong : checked r#"assert.sameValue(Math.ceil(0.1), 0); assert.sameValue(Math.min(), Infinity);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.MathExact.Wrong.zero_sign
#print axioms JsProof.Test262.MathExact.Wrong.nan_overrides
#print axioms JsProof.Test262.MathExact.Wrong.tie_away
#print axioms JsProof.Test262.MathExact.Wrong.no_wrap
#print axioms JsProof.Test262.MathExact.Wrong.wrong_limit
#print axioms JsProof.Test262.MathExact.Wrong.not_cast
#print axioms JsProof.Test262.MathExact.Wrong.first_wrong

end JsProof.Test262.MathExact.Wrong
