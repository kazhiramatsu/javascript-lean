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

theorem direct_simple : checked r#"var leftText = "A red pet saw a red pet";
var rightText = "x🐦x🐦";
let found = null;
assert.sameValue(leftText.match(/(?<animal>pet|dog)/).groups.animal, "pet");"# = some true := by kernel_rfl

theorem direct_spelling : checked r#"var leftText = "A red pet saw a red pet";
var rightText = "x🐦x🐦";
let found = null;
assert.sameValue(leftText.match(/(?<\uD801\uDC28>red)/u).groups.\u{10428}, "red");"# = some true := by kernel_rfl

theorem direct_words : checked r#"var leftText = "A red pet saw a red pet";
var rightText = "x🐦x🐦";
let found = null;
assert.sameValue(leftText.match(/(?<π>r\w*\W\w*)/).groups.\u03C0, "red pet");"# = some true := by kernel_rfl

theorem direct_digit : checked r#"var leftText = "A red pet saw a red pet";
var rightText = "x🐦x🐦";
let found = null;
assert.sameValue(leftText.match(/(?<q𝟮>red)/u).groups.q\u{1D7EE}, "red");"# = some true := by kernel_rfl

theorem direct_dot : checked r#"var leftText = "A red pet saw a red pet";
var rightText = "x🐦x🐦";
let found = null;
assert.sameValue(rightText.match(/(?<bird>x.)/u).groups.bird, "x🐦");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpNameMatch.Controls

#print axioms JsProof.Test262.RegExpNameMatch.Controls.direct_simple
#print axioms JsProof.Test262.RegExpNameMatch.Controls.direct_spelling
#print axioms JsProof.Test262.RegExpNameMatch.Controls.direct_words
#print axioms JsProof.Test262.RegExpNameMatch.Controls.direct_digit
#print axioms JsProof.Test262.RegExpNameMatch.Controls.direct_dot
