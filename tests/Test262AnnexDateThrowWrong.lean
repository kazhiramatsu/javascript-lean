import Test262AnnexDateThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDateThrow.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := AnnexDateThrow.lexAll s | none
  let c ← AnnexDateThrow.parse ts
  return AnnexDateThrow.check c

theorem symbol_exception : checked r#"var date = new Date(5);
var symbol = Symbol('year');
var year = {valueOf: function(){ throw new Test262Error(); }};
assert.throws(Test262Error, function(){ date.setYear(year); }, "exception");
assert.throws(Test262Error, function(){ date.setYear(symbol); }, "symbol");"# = some false := by kernel_rfl
theorem own_exception : checked r#"var date = new Date(5);
var symbol = Symbol('year');
var year = {valueOf: function(){ throw new Test262Error(); }};
assert.throws(TypeError, function(){ date.setYear(year); }, "exception");
assert.throws(TypeError, function(){ date.setYear(symbol); }, "symbol");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.AnnexDateThrow.Wrong.symbol_exception
#print axioms JsProof.Test262.AnnexDateThrow.Wrong.own_exception

end JsProof.Test262.AnnexDateThrow.Wrong
