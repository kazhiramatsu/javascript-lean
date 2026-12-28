import Test262RegExpNameMatch
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpNameMatch.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_key : checked r#"var leftText = "A red pet saw a red pet";
var rightText = "x🐦x🐦";
let found = null;
assert.sameValue(leftText.match(/(?<δ>red)/).groups.Δ, "red");"# = some false := by kernel_rfl

theorem bad_slot : checked r#"var leftText = "A red pet saw a red pet";
var rightText = "x🐦x🐦";
let found = null;
found = leftText.match(/(?<w>red)(.*?)(\k<w>)/);
assert.sameValue(found[2], "red");"# = some false := by kernel_rfl

theorem bad_units : checked r#"var leftText = "A red pet saw a red pet";
var rightText = "x🐦x🐦";
let found = null;
assert.sameValue(rightText.match(/(?<bird>x.)/).groups.bird, "x🐦");"# = some false := by kernel_rfl

theorem bad_saved : checked r#"var leftText = "A red pet saw a red pet";
var rightText = "x🐦x🐦";
let found = null;
found = leftText.match(/(?<a>pet)/);
found = rightText.match(/(?<a>x.)/u);
assert.sameValue(found.groups.a, "pet");"# = some false := by kernel_rfl

theorem bad_greedy : checked r#"var leftText = "A red pet saw a red pet";
var rightText = "x🐦x🐦";
let found = null;
found = leftText.match(/(?<word>red).*(?<other>pet)/);
assert.sameValue(found[0], "red pet");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpNameMatch.Controls

#print axioms JsProof.Test262.RegExpNameMatch.Controls.bad_key
#print axioms JsProof.Test262.RegExpNameMatch.Controls.bad_slot
#print axioms JsProof.Test262.RegExpNameMatch.Controls.bad_units
#print axioms JsProof.Test262.RegExpNameMatch.Controls.bad_saved
#print axioms JsProof.Test262.RegExpNameMatch.Controls.bad_greedy
