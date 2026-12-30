import Test262EmojiSets
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EmojiSets.Boundary

private def admitted (s : String) : Bool := EmojiSets.candidate .v16 s

theorem excluded_flag : admitted r#"

testPropertyOfStrings({
  regExp: /^\p{Emoji_Keycap_Sequence}+$/u,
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
"# = false := by kernel_rfl
theorem excluded_label : admitted r#"

testPropertyOfStrings({
  regExp: /^\p{Emoji_Keycap_Sequence}+$/v,
  expression: "\\p{Basic_Emoji}",
  matchStrings: [
    "*\uFE0F\u20E3"
  ],
  nonMatchStrings: [
    "*\uFE0F",
    "\u20E3",
    "\uFE0F"
  ],
});
"# = false := by kernel_rfl
theorem excluded_unanchored : admitted r#"

testPropertyOfStrings({
  regExp: /\p{Emoji_Keycap_Sequence}+$/v,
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
"# = false := by kernel_rfl
theorem excluded_star : admitted r#"

testPropertyOfStrings({
  regExp: /^\p{Emoji_Keycap_Sequence}*$/v,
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
"# = false := by kernel_rfl
theorem excluded_stray : admitted r#"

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
other();"# = false := by kernel_rfl
theorem excluded_slash : admitted r#"

testPropertyOfStrings({
  regExp: /^\p{Emoji_Keycap_Sequence}+$/v,
  expression: "\\p{Emoji_Keycap_Sequence}",
  matchStrings: [
    "*\uFE0F" + "\u20E3"
  ],
  nonMatchStrings: [
    "*\uFE0F",
    "\u20E3",
    "\uFE0F"
  ],
});
"# = false := by kernel_rfl
theorem excluded_surrogate : admitted r#"

testPropertyOfStrings({
  regExp: /^\p{Emoji_Keycap_Sequence}+$/v,
  expression: "\\p{Emoji_Keycap_Sequence}",
  matchStrings: [
    "\uD800"
  ],
  nonMatchStrings: [
    "*\uFE0F",
    "\u20E3",
    "\uFE0F"
  ],
});
"# = false := by kernel_rfl

#print axioms JsProof.Test262.EmojiSets.Boundary.excluded_flag
#print axioms JsProof.Test262.EmojiSets.Boundary.excluded_label
#print axioms JsProof.Test262.EmojiSets.Boundary.excluded_unanchored
#print axioms JsProof.Test262.EmojiSets.Boundary.excluded_star
#print axioms JsProof.Test262.EmojiSets.Boundary.excluded_stray
#print axioms JsProof.Test262.EmojiSets.Boundary.excluded_slash
#print axioms JsProof.Test262.EmojiSets.Boundary.excluded_surrogate

end JsProof.Test262.EmojiSets.Boundary
