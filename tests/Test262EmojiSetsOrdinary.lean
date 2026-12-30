import Test262EmojiSets
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EmojiSets.Ordinary

private def checked (s : String) : Option Bool := do
  let p ← EmojiSets.propose s
  guard (p.source == s)
  return p.check .v16

theorem cap : checked r#"

testPropertyOfStrings({
  regExp: /^\p{Emoji_Keycap_Sequence}+$/v,
  expression: "\\p{Emoji_Keycap_Sequence}",
  matchStrings: [
    "*\uFE0F\u20E3"
  ],
  nonMatchStrings: [
    "*\uFE0F",
    "\u20E3",
    "\uFE0F"
  ],
});
"# = some true := by kernel_rfl
theorem flag : checked r#"

testPropertyOfStrings({
  regExp: /^\p{RGI_Emoji_Flag_Sequence}+$/v,
  expression: "\\p{RGI_Emoji_Flag_Sequence}",
  matchStrings: [
    "\u{1F1EF}\u{1F1F5}"
  ],
  nonMatchStrings: [
    "\u{1F1EF}"
  ],
});
"# = some true := by kernel_rfl
theorem adjacent : checked r#"

testPropertyOfStrings({
  regExp: /^\p{RGI_Emoji}+$/v,
  expression: "\\p{RGI_Emoji}",
  matchStrings: [
    "\u{1F600}",
    "\u2764\uFE0F",
    "\u{1F602}"
  ],
});
"# = some true := by kernel_rfl
theorem select : checked r#"

testPropertyOfStrings({
  regExp: /^\p{Basic_Emoji}+$/v,
  expression: "\\p{Basic_Emoji}",
  matchStrings: [
    "\xA9\uFE0F"
  ],
  nonMatchStrings: [
    "\xA9"
  ],
});
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.EmojiSets.Ordinary.cap
#print axioms JsProof.Test262.EmojiSets.Ordinary.flag
#print axioms JsProof.Test262.EmojiSets.Ordinary.adjacent
#print axioms JsProof.Test262.EmojiSets.Ordinary.select

end JsProof.Test262.EmojiSets.Ordinary
