import Test262RegExpLegacyArray
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLegacyArray.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_item : checked r#"var actual = /([\d-a])/.exec("-");
var expected = ["-","a"]; expected.index = 0; expected.input = "-";
assert.sameValue(actual.length, expected.length); assert.sameValue(actual.index, expected.index); assert.sameValue(actual.input, expected.input);
for(var i=0; i < expected.length; i++) { assert.sameValue(actual[i], expected[i], "item " + i); }"# = some false := by kernel_rfl

theorem wrong_index : checked r#"var actual = /[\141-\143]+/.exec("Zbc");
var expected = ["bc"]; expected.index = 0; expected.input = "Zbc";
assert.sameValue(actual.length, expected.length); assert.sameValue(actual.index, expected.index); assert.sameValue(actual.input, expected.input);
for(var i=0; i < expected.length; i++) { assert.sameValue(actual[i], expected[i], "item " + i); }"# = some false := by kernel_rfl

theorem wrong_size : checked r#"var actual = /(\Bz)/.exec("Az");
var expected = ["z"]; expected.index = 1; expected.input = "Az";
assert.sameValue(actual.length, expected.length); assert.sameValue(actual.index, expected.index); assert.sameValue(actual.input, expected.input);
for(var i=0; i < expected.length; i++) { assert.sameValue(actual[i], expected[i], "item " + i); }"# = some false := by kernel_rfl

end JsProof.Test262.RegExpLegacyArray.Controls

#print axioms JsProof.Test262.RegExpLegacyArray.Controls.wrong_item
#print axioms JsProof.Test262.RegExpLegacyArray.Controls.wrong_index
#print axioms JsProof.Test262.RegExpLegacyArray.Controls.wrong_size
