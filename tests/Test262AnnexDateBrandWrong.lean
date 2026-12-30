import Test262AnnexDateBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDateBrand.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := AnnexDateBrand.lexAll s | none
  let c ← AnnexDateBrand.parse ts
  return AnnexDateBrand.check c

theorem wrong_exception : checked r#"var setYear = Date.prototype.setYear;
assert.sameValue(typeof setYear, 'function');
assert.throws(RangeError, function(){ setYear.call(42); }, "attempt");"# = some false := by kernel_rfl
theorem wrong_kind : checked r#"var getYear = Date.prototype.getYear;
assert.sameValue(typeof getYear, 'object');
assert.throws(TypeError, function(){ getYear.call({}); }, "attempt");"# = some false := by kernel_rfl
theorem wrong_later : checked r#"var getYear = Date.prototype.getYear;
assert.sameValue(typeof getYear, 'function');
assert.throws(TypeError, function(){ getYear.call({}, 1); }, "attempt");
assert.throws(RangeError, function(){ getYear.call(null); });"# = some false := by kernel_rfl

#print axioms JsProof.Test262.AnnexDateBrand.Wrong.wrong_exception
#print axioms JsProof.Test262.AnnexDateBrand.Wrong.wrong_kind
#print axioms JsProof.Test262.AnnexDateBrand.Wrong.wrong_later

end JsProof.Test262.AnnexDateBrand.Wrong
