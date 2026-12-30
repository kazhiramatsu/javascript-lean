import Test262DateFractionWrite
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateFractionWrite.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateFractionWrite.lexAll s | none
  let c ← DateFractionWrite.parse ts
  return DateFractionWrite.check c

theorem wrong_sign : checked r#"assert.sameValue(new Date(0).setUTCMilliseconds(-0.75),-0);"# = some false := by kernel_rfl
theorem wrong_day : checked r#"assert.sameValue(new Date(0).setUTCDate(1.75),86400000);"# = some false := by kernel_rfl
theorem wrong_short_year : checked r#"assert.sameValue(new Date(0).setUTCFullYear(1.5),-2177452800000);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateFractionWrite.Wrong.wrong_sign
#print axioms JsProof.Test262.DateFractionWrite.Wrong.wrong_day
#print axioms JsProof.Test262.DateFractionWrite.Wrong.wrong_short_year

end JsProof.Test262.DateFractionWrite.Wrong
