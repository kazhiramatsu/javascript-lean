import Test262DateWrappedText
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateWrappedText.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateWrappedText.lexAll s | none
  let c ← DateWrappedText.parse ts
  return DateWrappedText.check c

theorem utc_epoch : checked r#"assert.sameValue(new Date(new String('1970-01-01T00:00:00.000Z')).valueOf(), 0, 'UTC');"# = some true := by kernel_rfl
theorem prior_millisecond : checked r#"assert.sameValue(new Date(new String('1969-12-31T23:59:59.999Z')).valueOf(), -1, 'UTC');"# = some true := by kernel_rfl
theorem one_day : checked r#"assert.sameValue(new Date(new String('1970-01-02T00:00:00.000Z')).valueOf(), 86400000, 'UTC');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateWrappedText.Ordinary.utc_epoch
#print axioms JsProof.Test262.DateWrappedText.Ordinary.prior_millisecond
#print axioms JsProof.Test262.DateWrappedText.Ordinary.one_day

end JsProof.Test262.DateWrappedText.Ordinary
