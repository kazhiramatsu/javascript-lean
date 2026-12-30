import Test262AnnexDateThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDateThrow.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := AnnexDateThrow.lexAll s | none
  let c ← AnnexDateThrow.parse ts
  return AnnexDateThrow.check c

theorem rejected : checked r#"var date = new Date(5);
var symbol = Symbol('year');
var year = {valueOf: function(){ throw new Test262Error(); }};
assert.throws(Test262Error, function(){ date.setYear(year); }, "exception");
assert.throws(TypeError, function(){ date.setYear(symbol); }, "symbol");"# = some true := by kernel_rfl
theorem negative_time : checked r#"var date = new Date(-3);
var symbol = Symbol('');
var year = {valueOf: function(){ throw new Test262Error(); }};
assert.throws(Test262Error, function(){ date.setYear(year); }, "exception");
assert.throws(TypeError, function(){ date.setYear(symbol); }, "symbol");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.AnnexDateThrow.Ordinary.rejected
#print axioms JsProof.Test262.AnnexDateThrow.Ordinary.negative_time

end JsProof.Test262.AnnexDateThrow.Ordinary
