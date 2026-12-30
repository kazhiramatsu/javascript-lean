import Test262AnnexDateBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDateBrand.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := AnnexDateBrand.lexAll s | none
  let c ← AnnexDateBrand.parse ts
  return AnnexDateBrand.check c

theorem read_array : checked r#"var getYear = Date.prototype.getYear;
assert.sameValue(typeof getYear, 'function');
assert.throws(TypeError, function(){ getYear.call([]); }, "attempt");
assert.throws(TypeError, function(){ getYear.call(null); }, "attempt");
assert.throws(TypeError, function(){ getYear.call({}); }, "attempt");"# = some true := by kernel_rfl
theorem write_literal : checked r#"var setYear = Date.prototype.setYear;
assert.sameValue(typeof setYear, 'function');
assert.throws(TypeError, function(){ setYear.call({}, 9); }, "attempt");
assert.throws(TypeError, function(){ setYear.call(undefined, 1); }, "attempt");
assert.throws(TypeError, function(){ setYear.call(null, 4); }, "attempt");"# = some true := by kernel_rfl
theorem write_missing : checked r#"var setYear = Date.prototype.setYear;
assert.sameValue(typeof setYear, 'function');
assert.throws(TypeError, function(){ setYear.call(undefined); }, "attempt");"# = some true := by kernel_rfl
theorem read_extra : checked r#"var getYear = Date.prototype.getYear;
assert.sameValue(typeof getYear, 'function');
assert.throws(TypeError, function(){ getYear.call({}, 1); }, "attempt");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.AnnexDateBrand.Ordinary.read_array
#print axioms JsProof.Test262.AnnexDateBrand.Ordinary.write_literal
#print axioms JsProof.Test262.AnnexDateBrand.Ordinary.write_missing
#print axioms JsProof.Test262.AnnexDateBrand.Ordinary.read_extra

end JsProof.Test262.AnnexDateBrand.Ordinary
