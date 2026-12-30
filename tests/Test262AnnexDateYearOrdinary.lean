import Test262AnnexDateYear
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDateYear.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := AnnexDateYear.lexAll s | none
  let c ← AnnexDateYear.parse ts
  return AnnexDateYear.check c

theorem edge : checked r#"assert.sameValue(new Date(-1).getYear(), 69, "observe local year");
assert.sameValue(new Date(2004, 6).getYear(), 104, "observe local year");"# = some true := by kernel_rfl
theorem toward_zero : checked r#"var date;
date = new Date(1999,1);
date.setYear(-0.9999998);
assert.sameValue(date.getFullYear(), 1900, "year after conversion");
date = new Date(0);
date.setYear(99.999991);
assert.sameValue(date.getFullYear(), 1999, "year after conversion");"# = some true := by kernel_rfl
theorem stored : checked r#"var date = new Date(1980,3,2);
var expected = new Date(2007,3,2).valueOf();
assert.sameValue(date.setYear(2007), expected);
assert.sameValue(date.valueOf(), expected);"# = some true := by kernel_rfl
theorem no_arg : checked r#"var date;
date = new Date(1);
assert.sameValue(date.setYear(), NaN, "setter");
assert.sameValue(date.valueOf(), NaN, "subsequent read");"# = some true := by kernel_rfl
theorem no_number : checked r#"var date;
date = new Date(4);
assert.sameValue(date.setYear('abc'), NaN, "setter");
assert.sameValue(date.valueOf(), NaN, "subsequent read");"# = some true := by kernel_rfl
theorem limit : checked r#"var date;
date = new Date(1998,8,13);
assert.notSameValue(date.setYear(275760), NaN, "setter");
assert.notSameValue(date.valueOf(), NaN, "subsequent read");
date = new Date(2001,8,14);
assert.sameValue(date.setYear(275760), NaN, "setter");
assert.sameValue(date.valueOf(), NaN, "subsequent read");"# = some true := by kernel_rfl
theorem invalid_base : checked r#"var date;
date = new Date(NaN);
assert.sameValue(date.setYear(70), 0, "setter");
assert.sameValue(date.valueOf(), 0, "subsequent read");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.AnnexDateYear.Ordinary.edge
#print axioms JsProof.Test262.AnnexDateYear.Ordinary.toward_zero
#print axioms JsProof.Test262.AnnexDateYear.Ordinary.stored
#print axioms JsProof.Test262.AnnexDateYear.Ordinary.no_arg
#print axioms JsProof.Test262.AnnexDateYear.Ordinary.no_number
#print axioms JsProof.Test262.AnnexDateYear.Ordinary.limit
#print axioms JsProof.Test262.AnnexDateYear.Ordinary.invalid_base

end JsProof.Test262.AnnexDateYear.Ordinary
