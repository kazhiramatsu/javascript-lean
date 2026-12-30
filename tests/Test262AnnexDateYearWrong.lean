import Test262AnnexDateYear
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDateYear.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := AnnexDateYear.lexAll s | none
  let c ← AnnexDateYear.parse ts
  return AnnexDateYear.check c

theorem negative_zero : checked r#"assert.sameValue(new Date(1900, 6).getYear(), -0, "observe local year");"# = some false := by kernel_rfl
theorem sign : checked r#"var date;
date = new Date(0);
date.setYear(-1.001);
assert.sameValue(date.getFullYear(), 1900, "year after conversion");"# = some false := by kernel_rfl
theorem too_large : checked r#"var date;
date = new Date(0);
assert.sameValue(date.setYear(275761), 1, "setter");
assert.sameValue(date.valueOf(), 1, "subsequent read");"# = some false := by kernel_rfl
theorem saved_value : checked r#"var date = new Date(2001,0,2);
var expected = new Date(2001,0,3).valueOf();
assert.sameValue(date.setYear(2001), expected);
assert.sameValue(date.valueOf(), expected);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.AnnexDateYear.Wrong.negative_zero
#print axioms JsProof.Test262.AnnexDateYear.Wrong.sign
#print axioms JsProof.Test262.AnnexDateYear.Wrong.too_large
#print axioms JsProof.Test262.AnnexDateYear.Wrong.saved_value

end JsProof.Test262.AnnexDateYear.Wrong
