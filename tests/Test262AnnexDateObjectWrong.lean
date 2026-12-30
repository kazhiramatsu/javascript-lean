import Test262AnnexDateObject
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDateObject.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := AnnexDateObject.lexAll s | none
  let c ← AnnexDateObject.parse ts
  return AnnexDateObject.check c

theorem unexpected_number : checked r#"var date = new Date({}); assert.sameValue(date.getYear(), 70);"# = some false := by kernel_rfl
theorem wrong_stored : checked r#"var date = new Date({}); var expected = new Date(1974,0).valueOf(); assert.sameValue(date.setYear(74), expected, 'returned'); assert.notSameValue(date.valueOf(), expected, 'stored');"# = some false := by kernel_rfl
theorem wrong_month : checked r#"var date = new Date({}); var expected = new Date(1974,3).valueOf(); assert.sameValue(date.setYear(74), expected, 'returned'); assert.sameValue(date.valueOf(), expected, 'stored');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.AnnexDateObject.Wrong.unexpected_number
#print axioms JsProof.Test262.AnnexDateObject.Wrong.wrong_stored
#print axioms JsProof.Test262.AnnexDateObject.Wrong.wrong_month

end JsProof.Test262.AnnexDateObject.Wrong
