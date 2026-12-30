import Test262AnnexDateObject
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDateObject.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := AnnexDateObject.lexAll s | none
  let c ← AnnexDateObject.parse ts
  return AnnexDateObject.check c

theorem missing : checked r#"var date = new Date({}); assert.notSameValue(date.getYear(), 70);"# = some true := by kernel_rfl
theorem edited : checked r#"var date = new Date({}); var expected = new Date(1974,0).valueOf(); assert.sameValue(date.setYear(74), expected, 'returned'); assert.sameValue(date.valueOf(), expected, 'stored');"# = some true := by kernel_rfl
theorem displaced : checked r#"var date = new Date({}); var expected = new Date(1974,1).valueOf(); assert.notSameValue(date.setYear(74), expected, 'returned'); assert.notSameValue(date.valueOf(), expected, 'stored');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.AnnexDateObject.Ordinary.missing
#print axioms JsProof.Test262.AnnexDateObject.Ordinary.edited
#print axioms JsProof.Test262.AnnexDateObject.Ordinary.displaced

end JsProof.Test262.AnnexDateObject.Ordinary
