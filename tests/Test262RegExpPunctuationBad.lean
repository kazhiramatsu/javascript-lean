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

theorem bad_start : checked r#"var bag = "|^";
for (var index = 0; index < bag.length; ++index) {
  var result = new RegExp("\\" + bag[index], "g").exec(bag);
  assert.notSameValue(result, null, "wanted " + bag[index]);
  assert.sameValue(result[0], "^");
}"# = some false := by kernel_rfl

theorem bad_late : checked r#"var bag = "???*";
for (var index = 0; index < bag.length; ++index) {
  var result = new RegExp("\\" + bag[index], "g").exec(bag);
  assert.notSameValue(result, null, "wanted " + bag[index]);
  assert.sameValue(result[0], "?");
}"# = some false := by kernel_rfl

theorem bad_width : checked r#"var bag = "!";
for (var index = 0; index < bag.length; ++index) {
  var result = new RegExp("\\" + bag[index], "g").exec(bag);
  assert.notSameValue(result, null, "wanted " + bag[index]);
  assert.sameValue(result[0], "!!");
}"# = some false := by kernel_rfl

end JsProof.Test262.RegExpPunctuation.Controls

#print axioms JsProof.Test262.RegExpPunctuation.Controls.bad_start
#print axioms JsProof.Test262.RegExpPunctuation.Controls.bad_late
#print axioms JsProof.Test262.RegExpPunctuation.Controls.bad_width
