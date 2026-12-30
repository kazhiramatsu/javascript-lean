import Test262StringLocaleFields
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleFields.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringLocaleFields.lexAll s | none
  let c ← StringLocaleFields.parse ts
  return StringLocaleFields.check c

theorem changed_index : checked r#"var left = "AB".toLocaleLowerCase();
var right = "ax";
if (left.length !== right.length) { throw new Test262Error('guard' + left.length); }
if (left.index !== right.index) { throw new Test262Error('guard' + left.index); }
if (left.input !== right.input) { throw new Test262Error('guard' + left.input); }
if (left[1] !== right[1]) { throw new Test262Error('guard' + left[1]); }"# = some false := by kernel_rfl
theorem mismatch_last : checked r#"var source = { valueOf: function() {}, toString: void 0 };
var left = new String(source).toLocaleUpperCase();
var right = "UNDEFINEd";
if (left.length !== right.length) { throw new Test262Error('guard' + left.length); }
if (left.index !== right.index) { throw new Test262Error('guard' + left.index); }
if (left.input !== right.input) { throw new Test262Error('guard' + left.input); }
for (var j = 0; j < right.length; j++) {
  if (left[j] !== right[j]) { throw new Test262Error('guard' + left[j]); }
}"# = some false := by kernel_rfl
theorem unexpected : checked r#"var sender = { toString: function() { throw "stop"; } };
sender.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
try {
  var result = sender.toLocaleLowerCase();
  throw new Test262Error("missed");
} catch (reason) {
  if (reason !== "other") { throw new Test262Error("wrong"); }
}"# = some false := by kernel_rfl
theorem wrong_size : checked r#"var left = "".toLocaleLowerCase();
var right = "not empty";
if (left.length !== right.length) { throw new Test262Error('guard' + left.length); }
if (left.index !== right.index) { throw new Test262Error('guard' + left.index); }
if (left.input !== right.input) { throw new Test262Error('guard' + left.input); }
if (left[0] !== right[0]) { throw new Test262Error('guard' + left[0]); }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleFields.Wrong.changed_index
#print axioms JsProof.Test262.StringLocaleFields.Wrong.mismatch_last
#print axioms JsProof.Test262.StringLocaleFields.Wrong.unexpected
#print axioms JsProof.Test262.StringLocaleFields.Wrong.wrong_size

end JsProof.Test262.StringLocaleFields.Wrong
