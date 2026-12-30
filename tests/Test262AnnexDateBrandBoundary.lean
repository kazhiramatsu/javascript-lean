import Test262AnnexDateBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDateBrand.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := AnnexDateBrand.lexAll s | return false
  return (AnnexDateBrand.parse ts).isSome

theorem excluded_saved : admitted r#"var getYear = Date.prototype.getYear;
assert.sameValue(typeof getYear, 'function');
assert.throws(TypeError, function(){ setYear.call({}, 1); }, "attempt");"# = false := by kernel_rfl
theorem excluded_member : admitted r#"var getYear = Date.prototype.setYear;
assert.sameValue(typeof getYear, 'function');
assert.throws(TypeError, function(){ getYear.call({}, 1); }, "attempt");"# = false := by kernel_rfl
theorem excluded_no_try : admitted r#"var getYear = Date.prototype.getYear;
assert.sameValue(typeof getYear, 'function');
"# = false := by kernel_rfl
theorem excluded_arg : admitted r#"var setYear = Date.prototype.setYear;
assert.sameValue(typeof setYear, 'function');
assert.throws(TypeError, function(){ setYear.call(new Date(1)); }, "attempt");"# = false := by kernel_rfl
theorem excluded_side : admitted r#"var setYear = Date.prototype.setYear;
assert.sameValue(typeof setYear, 'function');
assert.throws(TypeError, function(){ setYear.call(1, f()); }, "attempt");"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"var getYear = Date.prototype.getYear;
assert.sameValue(typeof getYear, 'function');
assert.throws(TypeError, function(){ getYear.call({}, 1); }, "attempt"); print(0);"# = false := by kernel_rfl
theorem excluded_ctor : admitted r#"var getYear = Date.__proto__.getYear;
assert.sameValue(typeof getYear, 'function');
assert.throws(TypeError, function(){ getYear.call({}, 1); }, "attempt");"# = false := by kernel_rfl

#print axioms JsProof.Test262.AnnexDateBrand.Boundary.excluded_saved
#print axioms JsProof.Test262.AnnexDateBrand.Boundary.excluded_member
#print axioms JsProof.Test262.AnnexDateBrand.Boundary.excluded_no_try
#print axioms JsProof.Test262.AnnexDateBrand.Boundary.excluded_arg
#print axioms JsProof.Test262.AnnexDateBrand.Boundary.excluded_side
#print axioms JsProof.Test262.AnnexDateBrand.Boundary.excluded_tail
#print axioms JsProof.Test262.AnnexDateBrand.Boundary.excluded_ctor

end JsProof.Test262.AnnexDateBrand.Boundary
