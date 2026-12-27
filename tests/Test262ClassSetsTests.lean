import Test262ClassSetsRead
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

namespace JsProof.Test262.ClassSets.Controls
open RegExp.Sets

def digits : Pattern := ⟨.digit,.union,.keycap⟩

theorem plus_empty : test digits [] = false := by kernel_rfl

theorem shorter : test digits [0x35] = true := by kernel_rfl

theorem longer : test digits [0x35,0xFE0F,0x20E3] = true := by kernel_rfl

theorem joined_prefix : test digits [0x30,0x31,0xFE0F,0x20E3,0x32] = true := by kernel_rfl

theorem anchor : test digits [0x35,0xFE0F] = false := by kernel_rfl

theorem suffix : test digits [0xFE0F,0x20E3] = false := by kernel_rfl

theorem whole_word : test ⟨.keycap,.difference,.digit⟩ [0x39,0xFE0F,0x20E3] = true := by kernel_rfl

theorem only_common : test ⟨.keycap,.intersection,.alternatives⟩ [0x39,0xFE0F,0x20E3] = true := by kernel_rfl

theorem missing_selector : test digits [0x30,0x20E3] = false := by kernel_rfl

theorem other_digit : test ⟨.alternatives,.intersection,.range⟩ [0x39] = false := by kernel_rfl

theorem hex_upper : test ⟨.hexDigit,.difference,.digit⟩ [65,102] = true := by kernel_rfl

theorem hex_excluded : test ⟨.hexDigit,.difference,.digit⟩ [65,48] = false := by kernel_rfl

theorem empty_class : (Program.mk ⟨.range,.difference,.digit⟩ [] [[48],[0x1F1EA]]).check = true := by kernel_rfl

theorem checked_each : (Program.mk digits [[48]] [[48],[0x1F1EA]]).check = false := by kernel_rfl

theorem invalid_utf16 : (Program.mk digits [[48]] [[0xD800]]).check = false := by kernel_rfl

theorem reject_quote : (Program.mk digits [[48]] [[34]]).check = false := by kernel_rfl

theorem reject_backslash : (Program.mk digits [[48]] [[92]]).check = false := by kernel_rfl

theorem render : (Program.mk digits [[56],[42,0xFE0F,0x20E3],[57,0xFE0F,0x20E3]] [[70],[0x1F1E8,0x1F1F4]]).source = r#"

testExtendedCharacterClass({
  regExp: /^[\d\p{Emoji_Keycap_Sequence}]+$/v,
  expression: "[\d\p{Emoji_Keycap_Sequence}]",
  matchStrings: [
    "8",
    "*\uFE0F\u20E3",
    "9\uFE0F\u20E3"
  ],
  nonMatchStrings: [
    "F",
    "\u{1F1E8}\u{1F1F4}"
  ],
});
"# := by kernel_rfl

end JsProof.Test262.ClassSets.Controls

#print axioms JsProof.RegExp.Sets.Pattern.membership
#print axioms JsProof.RegExp.Sets.Pattern.difference
#print axioms JsProof.RegExp.Sets.range_digit
#print axioms JsProof.RegExp.Sets.keycap
#print axioms JsProof.RegExp.Sets.finish_add
#print axioms JsProof.RegExp.Sets.Run.complete
#print axioms JsProof.RegExp.Sets.finish_sound
#print axioms JsProof.RegExp.Sets.test_iff
#print axioms JsProof.RegExp.Sets.separate
#print axioms JsProof.RegExp.Sets.packed
#print axioms JsProof.RegExp.Sets.decoding
#print axioms JsProof.RegExp.Sets.tested_ok
#print axioms JsProof.RegExp.Sets.joined
#print axioms JsProof.RegExp.Sets.checks_sound
#print axioms JsProof.RegExp.Sets.each_tested
#print axioms JsProof.Test262.ClassSets.pass
#print axioms JsProof.Test262.ClassSets.returns
#print axioms JsProof.Test262.ClassSets.Returns.positive_path
#print axioms JsProof.Test262.ClassSets.Returns.negative_path
#print axioms JsProof.Test262.ClassSets.Controls.plus_empty
#print axioms JsProof.Test262.ClassSets.Controls.shorter
#print axioms JsProof.Test262.ClassSets.Controls.longer
#print axioms JsProof.Test262.ClassSets.Controls.joined_prefix
#print axioms JsProof.Test262.ClassSets.Controls.anchor
#print axioms JsProof.Test262.ClassSets.Controls.suffix
#print axioms JsProof.Test262.ClassSets.Controls.whole_word
#print axioms JsProof.Test262.ClassSets.Controls.only_common
#print axioms JsProof.Test262.ClassSets.Controls.missing_selector
#print axioms JsProof.Test262.ClassSets.Controls.other_digit
#print axioms JsProof.Test262.ClassSets.Controls.hex_upper
#print axioms JsProof.Test262.ClassSets.Controls.hex_excluded
#print axioms JsProof.Test262.ClassSets.Controls.empty_class
#print axioms JsProof.Test262.ClassSets.Controls.checked_each
#print axioms JsProof.Test262.ClassSets.Controls.invalid_utf16
#print axioms JsProof.Test262.ClassSets.Controls.reject_quote
#print axioms JsProof.Test262.ClassSets.Controls.reject_backslash
#print axioms JsProof.Test262.ClassSets.Controls.render
