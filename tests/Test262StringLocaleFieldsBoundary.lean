import Test262StringLocaleFields
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleFields.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringLocaleFields.lexAll s | return false
  return (StringLocaleFields.parse ts).isSome

theorem excluded_legacy : admitted r#"var left = "true".toUpperCase();
var right = "TRUE";
if (left.length !== right.length) { throw new Test262Error('guard' + left.length); }
if (left.index !== right.index) { throw new Test262Error('guard' + left.index); }
if (left.input !== right.input) { throw new Test262Error('guard' + left.input); }
if (left[0] !== right[0]) { throw new Test262Error('guard' + left[0]); }"# = false := by kernel_rfl
theorem excluded_operand : admitted r#"var left = "true".toLocaleUpperCase(1);
var right = "TRUE";
if (left.length !== right.length) { throw new Test262Error('guard' + left.length); }
if (left.index !== right.index) { throw new Test262Error('guard' + left.index); }
if (left.input !== right.input) { throw new Test262Error('guard' + left.input); }
if (left[0] !== right[0]) { throw new Test262Error('guard' + left[0]); }"# = false := by kernel_rfl
theorem excluded_symbol : admitted r#"var left = "true".toLocaleUpperCase();
var right = "TRUE";
if (left.length !== right.length) { throw new Test262Error('guard' + left.length); }
if (left.symbol !== right.index) { throw new Test262Error('guard' + left.index); }
if (left.input !== right.input) { throw new Test262Error('guard' + left.input); }
if (left[0] !== right[0]) { throw new Test262Error('guard' + left[0]); }"# = false := by kernel_rfl
theorem excluded_bad_index : admitted r#"var left = "true".toLocaleUpperCase();
var right = "TRUE";
if (left.length !== right.length) { throw new Test262Error('guard' + left.length); }
if (left.index !== right.index) { throw new Test262Error('guard' + left.index); }
if (left.input !== right.input) { throw new Test262Error('guard' + left.input); }
if (left[0] !== right[1]) { throw new Test262Error('guard' + left[0]); }"# = false := by kernel_rfl
theorem excluded_later : admitted r#"var left = "true".toLocaleUpperCase();
var right = "TRUE";
if (left.length !== right.length) { throw new Test262Error('guard' + left.length); }
if (left.index !== right.index) { throw new Test262Error('guard' + left.index); }
if (left.input !== right.input) { throw new Test262Error('guard' + left.input); }
if (left[0] !== right[0]) { throw new Test262Error('guard' + left[0]); }alert(0);"# = false := by kernel_rfl
theorem excluded_catch_bind : admitted r#"var sender = { toString: function() { throw "stop"; } };
sender.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
try {
  var result = sender.toLocaleLowerCase();
  throw new Test262Error("missed");
} catch (sender) {
  if (reason !== "stop") { throw new Test262Error("wrong"); }
}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var sender = { toString: function() { throw "stop"; } };
sender.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
try {
  var sender = sender.toLocaleLowerCase();
  throw new Test262Error("missed");
} catch (reason) {
  if (reason !== "stop") { throw new Test262Error("wrong"); }
}"# = false := by kernel_rfl
theorem excluded_return_line : admitted r#"var sender = { toString: function() { throw
"stop"; } };
sender.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
try {
  var result = sender.toLocaleLowerCase();
  throw new Test262Error("missed");
} catch (reason) {
  if (reason !== "stop") { throw new Test262Error("wrong"); }
}"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleFields.Boundary.excluded_legacy
#print axioms JsProof.Test262.StringLocaleFields.Boundary.excluded_operand
#print axioms JsProof.Test262.StringLocaleFields.Boundary.excluded_symbol
#print axioms JsProof.Test262.StringLocaleFields.Boundary.excluded_bad_index
#print axioms JsProof.Test262.StringLocaleFields.Boundary.excluded_later
#print axioms JsProof.Test262.StringLocaleFields.Boundary.excluded_catch_bind
#print axioms JsProof.Test262.StringLocaleFields.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringLocaleFields.Boundary.excluded_return_line

end JsProof.Test262.StringLocaleFields.Boundary
