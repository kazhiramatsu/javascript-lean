import Test262DateWrappedText
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateWrappedText.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateWrappedText.lexAll s | none
  let c ← DateWrappedText.parse ts
  return DateWrappedText.check c

theorem wrong_day : checked r#"assert.sameValue(new Date(new String('1970-01-02T00:00:00.000Z')).valueOf(), 0, 'UTC');"# = some false := by kernel_rfl
theorem bad_naive : checked r#"assert.sameValue(new Date(new String('1970-01-01T00:00:00.000Z')).valueOf(), NaN, 'UTC');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateWrappedText.Wrong.wrong_day
#print axioms JsProof.Test262.DateWrappedText.Wrong.bad_naive

end JsProof.Test262.DateWrappedText.Wrong
