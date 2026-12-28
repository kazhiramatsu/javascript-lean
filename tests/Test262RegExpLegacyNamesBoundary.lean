import Test262RegExpLegacyNames
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyNames.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_other : accepted "assert(/(?<tag>\\a)\\k<other>/.test(\"aother\"));" = false := by kernel_rfl

theorem excluded_second : accepted "assert(/(?<tag>\\k)/.test(\"k\"));" = false := by kernel_rfl

theorem excluded_label : accepted "assert(/(?<0x>a)/.test(\"a\"));" = false := by kernel_rfl

theorem excluded_twice : accepted "assert(/(?<x>a)(?<x>b)/.test(\"ab\"));" = false := by kernel_rfl

theorem excluded_braces : accepted "assert(/(?<id>x)+/.test(\"xx\"));" = false := by kernel_rfl

theorem excluded_unicode : accepted "assert(/\\k<u>/u.test(\"k<u>\"));" = false := by kernel_rfl

theorem excluded_array : accepted "assert.compareArray([\"a\"],\"ba\".match(/a/g));" = false := by kernel_rfl

theorem excluded_shadow : accepted "const a = \"aa\"; assert.compareArray([\"a\"],a.match(/a/));" = false := by kernel_rfl

theorem excluded_tail : accepted "assert(/z/.test(\"z\")); bad();" = false := by kernel_rfl

end JsProof.Test262.RegExpLegacyNames.Boundary

#print axioms JsProof.Test262.RegExpLegacyNames.Boundary.excluded_other
#print axioms JsProof.Test262.RegExpLegacyNames.Boundary.excluded_second
#print axioms JsProof.Test262.RegExpLegacyNames.Boundary.excluded_label
#print axioms JsProof.Test262.RegExpLegacyNames.Boundary.excluded_twice
#print axioms JsProof.Test262.RegExpLegacyNames.Boundary.excluded_braces
#print axioms JsProof.Test262.RegExpLegacyNames.Boundary.excluded_unicode
#print axioms JsProof.Test262.RegExpLegacyNames.Boundary.excluded_array
#print axioms JsProof.Test262.RegExpLegacyNames.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpLegacyNames.Boundary.excluded_tail
