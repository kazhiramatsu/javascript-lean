import Test262RegExpNameMatch
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNameMatch.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var assert = \"A red pet saw a red pet\";\nvar rightText = \"x🐦x🐦\";\nlet found = null;\nassert.sameValue(assert.match(/(?<animal>pet|dog)/).groups.animal, \"pet\");" = false := by kernel_rfl

theorem excluded_reuse : accepted "var leftText = \"A red pet saw a red pet\";\nvar leftText = \"x🐦x🐦\";\nlet found = null;\nassert.sameValue(leftText.match(/(?<animal>pet|dog)/).groups.animal, \"pet\");" = false := by kernel_rfl

theorem excluded_lexical : accepted "var leftText = \"A red pet saw a red pet\";\nvar rightText = \"x🐦x🐦\";\nlet rightText = null;\nassert.sameValue(leftText.match(/(?<animal>pet|dog)/).groups.animal, \"pet\");" = false := by kernel_rfl

theorem excluded_method : accepted "var leftText = \"A red pet saw a red pet\";\nvar rightText = \"x🐦x🐦\";\nlet found = null;\nassert.sameValue(leftText.search(/(?<animal>pet|dog)/).groups.animal, \"pet\");" = false := by kernel_rfl

theorem excluded_option : accepted "var leftText = \"A red pet saw a red pet\";\nvar rightText = \"x🐦x🐦\";\nlet found = null;\nassert.sameValue(leftText.match(/(?<animal>pet|dog)/g).groups.animal, \"pet\");" = false := by kernel_rfl

theorem excluded_suffix : accepted "var leftText = \"A red pet saw a red pet\";\nvar rightText = \"x🐦x🐦\";\nlet found = null;\nassert.sameValue(leftText.match(/(?<animal>pet|dog)/).groups.animal, \"pet\"); leave();" = false := by kernel_rfl

theorem excluded_origin : accepted "var leftText = \"A red pet saw a red pet\";\nvar rightText = \"x🐦x🐦\";\nlet found = null;\nassert.sameValue(unknown.match(/(?<animal>pet|dog)/).groups.animal, \"pet\");" = false := by kernel_rfl

theorem excluded_number : accepted "var leftText = \"A red pet saw a red pet\";\nvar rightText = \"x🐦x🐦\";\nlet found = null;\nassert.sameValue(leftText.match(/(?<animal>pet|dog)/)[300], \"pet\");" = false := by kernel_rfl

theorem excluded_reserved : accepted "var leftText = \"A red pet saw a red pet\";\nvar rightText = \"x🐦x🐦\";\nlet const = null;\nassert.sameValue(leftText.match(/(?<animal>pet|dog)/).groups.animal, \"pet\");" = false := by kernel_rfl

theorem excluded_duplicate : accepted "var leftText = \"A red pet saw a red pet\";\nvar rightText = \"x🐦x🐦\";\nlet found = null;\nassert.sameValue(leftText.match(/(?<animal>pet(?<animal>dog))/).groups.animal, \"pet\");" = false := by kernel_rfl

theorem excluded_bad_ref : accepted "var leftText = \"A red pet saw a red pet\";\nvar rightText = \"x🐦x🐦\";\nlet found = null;\nfound = leftText.match(/(?<color>red)(.*?)(\\k<name>)/u);\nassert.sameValue(found[2], \" pet saw a \");\nassert.sameValue(found[3], \"red\");" = false := by kernel_rfl

theorem excluded_slot : accepted "var leftText = \"A red pet saw a red pet\";\nvar rightText = \"x🐦x🐦\";\nlet found = null;\nother = leftText.match(/(?<color>red)(.*?)(\\k<color>)/u);\nassert.sameValue(found[2], \" pet saw a \");\nassert.sameValue(found[3], \"red\");" = false := by kernel_rfl

theorem excluded_invalid : accepted "var leftText = \"A red pet saw a red pet\";\nvar rightText = \"x🐦x🐦\";\nlet found = null;\nassert.sameValue(leftText.match(/(?<1animal>pet|dog)/).groups.animal, \"pet\");" = false := by kernel_rfl

theorem excluded_partial : accepted "var leftText = \"A red pet saw a red pet\";\nvar rightText = \"x🐦x🐦\";\nlet found = null;\n" = false := by kernel_rfl

end JsProof.Test262.RegExpNameMatch.Boundary

#print axioms JsProof.Test262.RegExpNameMatch.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpNameMatch.Boundary.excluded_reuse
#print axioms JsProof.Test262.RegExpNameMatch.Boundary.excluded_lexical
#print axioms JsProof.Test262.RegExpNameMatch.Boundary.excluded_method
#print axioms JsProof.Test262.RegExpNameMatch.Boundary.excluded_option
#print axioms JsProof.Test262.RegExpNameMatch.Boundary.excluded_suffix
#print axioms JsProof.Test262.RegExpNameMatch.Boundary.excluded_origin
#print axioms JsProof.Test262.RegExpNameMatch.Boundary.excluded_number
#print axioms JsProof.Test262.RegExpNameMatch.Boundary.excluded_reserved
#print axioms JsProof.Test262.RegExpNameMatch.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpNameMatch.Boundary.excluded_bad_ref
#print axioms JsProof.Test262.RegExpNameMatch.Boundary.excluded_slot
#print axioms JsProof.Test262.RegExpNameMatch.Boundary.excluded_invalid
#print axioms JsProof.Test262.RegExpNameMatch.Boundary.excluded_partial
