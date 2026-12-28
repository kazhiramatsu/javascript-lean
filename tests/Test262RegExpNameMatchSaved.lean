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

theorem saved_order : checked r#"var leftText = "A red pet saw a red pet";
var rightText = "x🐦x🐦";
let found = null;
found = leftText.match(/(?<first>red).*(?<last>pet)/);
assert.sameValue(found.groups.first, "red");
assert.sameValue(found[2], "pet");"# = some true := by kernel_rfl

theorem saved_lazy : checked r#"var leftText = "A red pet saw a red pet";
var rightText = "x🐦x🐦";
let found = null;
found = leftText.match(/(?<color>red)(.*?)(\k<color>)/u);
assert.sameValue(found[2], " pet saw a ");
assert.sameValue(found[3], "red");"# = some true := by kernel_rfl

theorem saved_pair : checked r#"var leftText = "A red pet saw a red pet";
var rightText = "x🐦x🐦";
let found = null;
found = rightText.match(/(?<𐐨>x.)(\k<\u{10428}>)/u);
assert.sameValue(found.groups.𐐨, "x🐦");
assert.sameValue(found[2], "x🐦");"# = some true := by kernel_rfl

theorem saved_write : checked r#"var leftText = "A red pet saw a red pet";
var rightText = "x🐦x🐦";
let found = null;
found = leftText.match(/(?<a>pet)/);
found = rightText.match(/(?<a>x.)/u);
assert.sameValue(found.groups.a, "x🐦");"# = some true := by kernel_rfl

theorem saved_none : checked r#"var leftText = "A red pet saw a red pet";
var rightText = "x🐦x🐦";
let found = null;
found = leftText.match(/(?<missing>z)?(\k<missing>)A/);
assert.sameValue(found[2], "");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpNameMatch.Controls

#print axioms JsProof.Test262.RegExpNameMatch.Controls.saved_order
#print axioms JsProof.Test262.RegExpNameMatch.Controls.saved_lazy
#print axioms JsProof.Test262.RegExpNameMatch.Controls.saved_pair
#print axioms JsProof.Test262.RegExpNameMatch.Controls.saved_write
#print axioms JsProof.Test262.RegExpNameMatch.Controls.saved_none
