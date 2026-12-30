import Test262AnnexDateYear
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDateYear.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := AnnexDateYear.lexAll s | return false
  return (AnnexDateYear.parse ts).isSome

theorem excluded_clock : admitted r#"assert.sameValue(new Date().getYear(), 0, "observe local year");"# = false := by kernel_rfl
theorem excluded_object : admitted r#"assert.sameValue(new Date({}).getYear(), 0, "observe local year");"# = false := by kernel_rfl
theorem excluded_prototype : admitted r#"Date.prototype.getYear = 2;
var date = new Date(1980,3,2);
var expected = new Date(2007,3,2).valueOf();
assert.sameValue(date.setYear(2007), expected);
assert.sameValue(date.valueOf(), expected);"# = false := by kernel_rfl
theorem excluded_different : admitted r#"var date = new Date(1980,3,2);
var expected = new Date(2007,3,2).valueOf();
assert.sameValue(date.setYear(2007), expected);
assert.sameValue(expected.valueOf(), expected);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var date = new Date(1980,3,2);
var expected = new Date(2007,3,2).valueOf();
assert.sameValue(date.setYear(2007, 1), expected);
assert.sameValue(date.valueOf(), expected);"# = false := by kernel_rfl
theorem excluded_partial : admitted r#"var date = new Date(1980,3,2);
var expected = new Date(2007,3,2).valueOf();
assert.sameValue(date.setYear(2007), expected);
"# = false := by kernel_rfl
theorem excluded_radix : admitted r#"assert.sameValue(new Date(010).getYear(), 0, "observe local year");"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var NaN;
var date = new Date(1980,3,2);
var expected = new Date(2007,3,2).valueOf();
assert.sameValue(date.setYear(2007), expected);
assert.sameValue(date.valueOf(), expected);"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"var date = new Date(1980,3,2);
var expected = new Date(2007,3,2).valueOf();
assert.sameValue(date.setYear(2007), expected);
assert.sameValue(date.valueOf(), expected); ;"# = false := by kernel_rfl

#print axioms JsProof.Test262.AnnexDateYear.Boundary.excluded_clock
#print axioms JsProof.Test262.AnnexDateYear.Boundary.excluded_object
#print axioms JsProof.Test262.AnnexDateYear.Boundary.excluded_prototype
#print axioms JsProof.Test262.AnnexDateYear.Boundary.excluded_different
#print axioms JsProof.Test262.AnnexDateYear.Boundary.excluded_extra
#print axioms JsProof.Test262.AnnexDateYear.Boundary.excluded_partial
#print axioms JsProof.Test262.AnnexDateYear.Boundary.excluded_radix
#print axioms JsProof.Test262.AnnexDateYear.Boundary.excluded_shadow
#print axioms JsProof.Test262.AnnexDateYear.Boundary.excluded_tail

end JsProof.Test262.AnnexDateYear.Boundary
