import Test262EmojiSets
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EmojiSets.Wrong

private def checked (s : String) : Option Bool := do
  let p ← EmojiSets.propose s
  guard (p.source == s)
  return p.check .v16

theorem missing_selector : checked r#"

testPropertyOfStrings({
  regExp: /^\p{Emoji_Keycap_Sequence}+$/v,
  expression: "\\p{Emoji_Keycap_Sequence}",
  matchStrings: [
    "*\u20E3"
  ],
});
"# = some false := by kernel_rfl
theorem lonely_region : checked r#"

testPropertyOfStrings({
  regExp: /^\p{RGI_Emoji_Flag_Sequence}+$/v,
  expression: "\\p{RGI_Emoji_Flag_Sequence}",
  matchStrings: [
    "\u{1F1F5}"
  ],
});
"# = some false := by kernel_rfl
theorem joined_failure : checked r#"

testPropertyOfStrings({
  regExp: /^\p{RGI_Emoji}+$/v,
  expression: "\\p{RGI_Emoji}",
  matchStrings: [
    "\u2764\uFE0F"
  ],
  nonMatchStrings: [
    "\u{1F600}"
  ],
});
"# = some false := by kernel_rfl
theorem short_form : checked r#"

testPropertyOfStrings({
  regExp: /^\p{Basic_Emoji}+$/v,
  expression: "\\p{Basic_Emoji}",
  matchStrings: [
    "\xA9"
  ],
});
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.EmojiSets.Wrong.missing_selector
#print axioms JsProof.Test262.EmojiSets.Wrong.lonely_region
#print axioms JsProof.Test262.EmojiSets.Wrong.joined_failure
#print axioms JsProof.Test262.EmojiSets.Wrong.short_form

end JsProof.Test262.EmojiSets.Wrong
