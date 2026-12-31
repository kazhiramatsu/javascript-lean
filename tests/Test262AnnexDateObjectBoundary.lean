import Test262AnnexDateObject
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDateObject.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := AnnexDateObject.lexAll s | return false
  return (AnnexDateObject.parse ts).isSome

theorem excluded_exotic : admitted r#"var date = new Date({ valueOf: () => 2 }); assert.notSameValue(date.getYear(), 70);"# = false := by kernel_rfl
theorem excluded_hook : admitted r#"var date = new Date({ [Symbol.toPrimitive]() { return ''; } }); assert.notSameValue(date.getYear(), 70);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var date = new Date(Object.create(null)); assert.notSameValue(date.getYear(), 70);"# = false := by kernel_rfl
theorem excluded_clock : admitted r#"var date = new Date(); assert.notSameValue(date.getYear(), 70);"# = false := by kernel_rfl
theorem excluded_other_date : admitted r#"var date = new Date({}); var expected = Date(1974,0).valueOf(); assert.sameValue(date.setYear(74), expected, 'returned'); assert.sameValue(date.valueOf(), expected, 'stored');"# = false := by kernel_rfl
theorem excluded_rest : admitted r#"var date = new Date({}); var expected = new Date(1974,0).valueOf(); assert.sameValue(date.setYear(74), expected, 'returned'); assert.sameValue(date.valueOf(), expected, 'stored');date.setYear(0);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var date = new Date({}); var expected = new Date(1974,0).valueOf(); assert.sameValue(date.setYear(74, 0), expected, 'returned'); assert.sameValue(date.valueOf(), expected, 'stored');"# = false := by kernel_rfl
theorem excluded_no_storage : admitted r#"var date = new Date({}); var expected = new Date(1974,0).valueOf(); assert.sameValue(date.setYear(74), expected, 'returned');"# = false := by kernel_rfl

#print axioms JsProof.Test262.AnnexDateObject.Boundary.excluded_exotic
#print axioms JsProof.Test262.AnnexDateObject.Boundary.excluded_hook
#print axioms JsProof.Test262.AnnexDateObject.Boundary.excluded_alias
#print axioms JsProof.Test262.AnnexDateObject.Boundary.excluded_clock
#print axioms JsProof.Test262.AnnexDateObject.Boundary.excluded_other_date
#print axioms JsProof.Test262.AnnexDateObject.Boundary.excluded_rest
#print axioms JsProof.Test262.AnnexDateObject.Boundary.excluded_extra
#print axioms JsProof.Test262.AnnexDateObject.Boundary.excluded_no_storage

end JsProof.Test262.AnnexDateObject.Boundary
