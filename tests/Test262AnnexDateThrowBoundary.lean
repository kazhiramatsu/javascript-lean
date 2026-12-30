import Test262AnnexDateThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AnnexDateThrow.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := AnnexDateThrow.lexAll s | return false
  return (AnnexDateThrow.parse ts).isSome

theorem excluded_throw_newline : admitted r#"var date = new Date(5);
var symbol = Symbol('year');
var year = {valueOf: function(){ throw
new Test262Error(); }};
assert.throws(Test262Error, function(){ date.setYear(year); }, "exception");
assert.throws(TypeError, function(){ date.setYear(symbol); }, "symbol");"# = false := by kernel_rfl
theorem excluded_thrown : admitted r#"var date = new Date(5);
var symbol = Symbol('year');
var year = {valueOf: function(){ throw new TypeError(); }};
assert.throws(Test262Error, function(){ date.setYear(year); }, "exception");
assert.throws(TypeError, function(){ date.setYear(symbol); }, "symbol");"# = false := by kernel_rfl
theorem excluded_called_twice : admitted r#"var date = new Date(5);
var symbol = Symbol('year');
var year = {valueOf: function(){ throw new Test262Error(); }};
assert.throws(Test262Error, function(){ date.setYear(year); }, "exception");
assert.throws(TypeError, function(){ date.setYear(year); }, "symbol");"# = false := by kernel_rfl
theorem excluded_method : admitted r#"var date = new Date(5);
var symbol = Symbol('year');
var year = {valueOf: function(){ throw new Test262Error(); }};
assert.throws(Test262Error, function(){ date.setFullYear(year); }, "exception");
assert.throws(TypeError, function(){ date.setYear(symbol); }, "symbol");"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var date = new Date(5);
var symbol = Symbol('year');
var year = {valueOf: function(){ throw new Test262Error(); }};
assert.throws(Test262Error, function(){ date.setYear(year); }, "exception");
assert.throws(TypeError, function(){ date.setYear(symbol); }, "symbol");assert(false);"# = false := by kernel_rfl
theorem excluded_invert : admitted r#"var date = new Date(5);
var symbol = Symbol('year');
var year = {valueOf: function(){ throw new Test262Error(); }};
assert.throws(Test262Error, function(){ date.setYear(symbol); }, "exception");
assert.throws(TypeError, function(){ date.setYear(symbol); }, "symbol");"# = false := by kernel_rfl

#print axioms JsProof.Test262.AnnexDateThrow.Boundary.excluded_throw_newline
#print axioms JsProof.Test262.AnnexDateThrow.Boundary.excluded_thrown
#print axioms JsProof.Test262.AnnexDateThrow.Boundary.excluded_called_twice
#print axioms JsProof.Test262.AnnexDateThrow.Boundary.excluded_method
#print axioms JsProof.Test262.AnnexDateThrow.Boundary.excluded_extra
#print axioms JsProof.Test262.AnnexDateThrow.Boundary.excluded_invert

end JsProof.Test262.AnnexDateThrow.Boundary
