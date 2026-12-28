import Test262RegExpPunctuation
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpPunctuation.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem char_symbols : checked r#"var bag = "*.?";
for (var index = 0; index < bag.length; ++index) {
  var result = new RegExp("\\" + bag[index], "g").exec(bag);
  assert.notSameValue(result, null, "wanted " + bag[index]);
  assert.sameValue(result[0], bag[index]);
}"# = some true := by kernel_rfl

theorem char_dollar : checked r#"var bag = "$" + "$";
for (var index = 0; index < bag.length; ++index) {
  var result = new RegExp("\\" + bag[index], "g").exec(bag);
  assert.notSameValue(result, null, "wanted " + bag[index]);
  assert.sameValue(result[0], "$");
}"# = some true := by kernel_rfl

theorem char_slash : checked r#"var bag = "\\" + "/";
for (var index = 0; index < bag.length; ++index) {
  var result = new RegExp("\\" + bag[index], "g").exec(bag);
  assert.notSameValue(result, null, "wanted " + bag[index]);
  assert.sameValue(result[0], bag[index]);
}"# = some true := by kernel_rfl

theorem char_quote : checked r#"var bag = "'" + "\"";
for (var index = 0; index < bag.length; ++index) {
  var result = new RegExp("\\" + bag[index], "g").exec(bag);
  assert.notSameValue(result, null, "wanted " + bag[index]);
  assert.sameValue(result[0], bag[index]);
}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpPunctuation.Controls

#print axioms JsProof.Test262.RegExpPunctuation.Controls.char_symbols
#print axioms JsProof.Test262.RegExpPunctuation.Controls.char_dollar
#print axioms JsProof.Test262.RegExpPunctuation.Controls.char_slash
#print axioms JsProof.Test262.RegExpPunctuation.Controls.char_quote
