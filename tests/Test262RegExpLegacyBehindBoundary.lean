import Test262RegExpLegacyBehind
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyBehind.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_group : accepted "assert(/(?<foo>x)(?<=x)\\k<foo>/.test(\"xx\"));" = false := by kernel_rfl

theorem excluded_word : accepted "assert(/\\b(?<=a)b/.test(\"ab\"));" = false := by kernel_rfl

theorem excluded_unicode : accepted "assert(/(?<=x)y/u.test(\"xy\"));" = false := by kernel_rfl

theorem excluded_sticky : accepted "assert(/(?<=x)y/y.test(\"xy\"));" = false := by kernel_rfl

theorem excluded_alternative : accepted "assert(/(?<=x|z)y/.test(\"xy\"));" = false := by kernel_rfl

theorem excluded_optional : accepted "assert(/(?<=z?)y/.test(\"xy\"));" = false := by kernel_rfl

theorem excluded_second : accepted "assert(/(?<=x)(?<!y)z/.test(\"xz\"));" = false := by kernel_rfl

theorem excluded_tail : accepted "assert(/(?<=x)y/.test(\"xy\")); throw 1;" = false := by kernel_rfl

end JsProof.Test262.RegExpLegacyBehind.Boundary

#print axioms JsProof.Test262.RegExpLegacyBehind.Boundary.excluded_group
#print axioms JsProof.Test262.RegExpLegacyBehind.Boundary.excluded_word
#print axioms JsProof.Test262.RegExpLegacyBehind.Boundary.excluded_unicode
#print axioms JsProof.Test262.RegExpLegacyBehind.Boundary.excluded_sticky
#print axioms JsProof.Test262.RegExpLegacyBehind.Boundary.excluded_alternative
#print axioms JsProof.Test262.RegExpLegacyBehind.Boundary.excluded_optional
#print axioms JsProof.Test262.RegExpLegacyBehind.Boundary.excluded_second
#print axioms JsProof.Test262.RegExpLegacyBehind.Boundary.excluded_tail
