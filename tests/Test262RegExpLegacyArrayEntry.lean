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

theorem entry_interval : checked r#"var actual = /[\141-\143]+/.exec("Zbc");
var expected = ["bc"]; expected.index = 1; expected.input = "Zbc";
assert.sameValue(actual.length, expected.length); assert.sameValue(actual.index, expected.index); assert.sameValue(actual.input, expected.input);
for(var i=0; i < expected.length; i++) { assert.sameValue(actual[i], expected[i], "item " + i); }"# = some true := by kernel_rfl

theorem entry_controls : checked r#"var actual = /[\c0-\c2]+/.exec("\u0010\u0011T");
var expected = ["\u0010\u0011"]; expected.index = 0; expected.input = "\u0010\u0011T";
assert.sameValue(actual.length, expected.length); assert.sameValue(actual.index, expected.index); assert.sameValue(actual.input, expected.input);
for(var i=0; i < expected.length; i++) { assert.sameValue(actual[i], expected[i], "item " + i); }"# = some true := by kernel_rfl

theorem entry_union : checked r#"var actual = /([\d-a])/.exec("-");
var expected = ["-","-"]; expected.index = 0; expected.input = "-";
assert.sameValue(actual.length, expected.length); assert.sameValue(actual.index, expected.index); assert.sameValue(actual.input, expected.input);
for(var i=0; i < expected.length; i++) { assert.sameValue(actual[i], expected[i], "item " + i); }"# = some true := by kernel_rfl

theorem entry_plain : checked r#"var actual = /z{q}/.exec("z{q}");
var expected = ["z{q}"]; expected.index = 0; expected.input = "z{q}";
assert.sameValue(actual.length, expected.length); assert.sameValue(actual.index, expected.index); assert.sameValue(actual.input, expected.input);
for(var i=0; i < expected.length; i++) { assert.sameValue(actual[i], expected[i]); }"# = some true := by kernel_rfl

theorem entry_forward : checked r#"var actual = /\1(a)/.exec("aa");
var expected = ["a","a"]; expected.index = 0; expected.input = "aa";
assert.sameValue(actual.length, expected.length); assert.sameValue(actual.index, expected.index); assert.sameValue(actual.input, expected.input);
for(var i=0; i < expected.length; i++) { assert.sameValue(actual[i], expected[i], "cell"); }"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLegacyArray.Controls

#print axioms JsProof.Test262.RegExpLegacyArray.Controls.entry_interval
#print axioms JsProof.Test262.RegExpLegacyArray.Controls.entry_controls
#print axioms JsProof.Test262.RegExpLegacyArray.Controls.entry_union
#print axioms JsProof.Test262.RegExpLegacyArray.Controls.entry_plain
#print axioms JsProof.Test262.RegExpLegacyArray.Controls.entry_forward
