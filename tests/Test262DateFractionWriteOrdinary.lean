import Test262DateFractionWrite
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateFractionWrite.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateFractionWrite.lexAll s | none
  let c ← DateFractionWrite.parse ts
  return DateFractionWrite.check c

theorem discard : checked r#"new Date(0).setMilliseconds(-0.25);"# = some true := by kernel_rfl
theorem truncated_day : checked r#"assert.sameValue(new Date(0).setUTCDate(1.75),+0);"# = some true := by kernel_rfl
theorem constructor_adjustment_absent : checked r#"assert.sameValue(new Date(0).setFullYear(1.5),-62135596800000);"# = some true := by kernel_rfl
theorem truncated_month : checked r#"assert.sameValue(new Date(0).setMonth(1.5),2678400000);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateFractionWrite.Ordinary.discard
#print axioms JsProof.Test262.DateFractionWrite.Ordinary.truncated_day
#print axioms JsProof.Test262.DateFractionWrite.Ordinary.constructor_adjustment_absent
#print axioms JsProof.Test262.DateFractionWrite.Ordinary.truncated_month

end JsProof.Test262.DateFractionWrite.Ordinary
