import Test262StringLocaleFields
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleFields.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringLocaleFields.lexAll s | none
  let c ← StringLocaleFields.parse ts
  return StringLocaleFields.check c

theorem abrupt_throw : checked r#"var sender = { toString: function() { throw "stop"; } };
sender.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
try {
  var result = sender.toLocaleLowerCase();
  throw new Test262Error("missed");
} catch (reason) {
  if (reason !== "stop") { throw new Test262Error("wrong"); }
}"# = some true := by kernel_rfl
theorem empty_index : checked r#"var left = "".toLocaleUpperCase();
var right = "";
if (left.length !== right.length) { throw new Test262Error('guard' + left.length); }
if (left.index !== right.index) { throw new Test262Error('guard' + left.index); }
if (left.input !== right.input) { throw new Test262Error('guard' + left.input); }
if (left[1] !== right[1]) { throw new Test262Error('guard' + left[1]); }"# = some true := by kernel_rfl
theorem one_position : checked r#"var left = "AB".toLocaleLowerCase();
var right = "ax";
if (left.length !== right.length) { throw new Test262Error('guard' + left.length); }
if (left.index !== right.index) { throw new Test262Error('guard' + left.index); }
if (left.input !== right.input) { throw new Test262Error('guard' + left.input); }
if (left[0] !== right[0]) { throw new Test262Error('guard' + left[0]); }"# = some true := by kernel_rfl
theorem inspect_all : checked r#"var source = { valueOf: function() {}, toString: void 0 };
var left = new String(source).toLocaleUpperCase();
var right = "UNDEFINED";
if (left.length !== right.length) { throw new Test262Error('guard' + left.length); }
if (left.index !== right.index) { throw new Test262Error('guard' + left.index); }
if (left.input !== right.input) { throw new Test262Error('guard' + left.input); }
for (var j = 0; j < right.length; j++) {
  if (left[j] !== right[j]) { throw new Test262Error('guard' + left[j]); }
}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleFields.Ordinary.abrupt_throw
#print axioms JsProof.Test262.StringLocaleFields.Ordinary.empty_index
#print axioms JsProof.Test262.StringLocaleFields.Ordinary.one_position
#print axioms JsProof.Test262.StringLocaleFields.Ordinary.inspect_all

end JsProof.Test262.StringLocaleFields.Ordinary
