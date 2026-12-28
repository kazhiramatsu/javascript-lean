import Test262RegExpLegacyMatch
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyMatch.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_unicode : accepted "assert(/\\A/u.test(\"A\"));" = false := by kernel_rfl

theorem excluded_sets : accepted "assert(/[x]/v.test(\"x\"));" = false := by kernel_rfl

theorem excluded_descending : accepted "assert(/[z-a]/.test(\"q\"));" = false := by kernel_rfl

theorem excluded_early : accepted "assert(/{42}/.test(\"{42}\"));" = false := by kernel_rfl

theorem excluded_quantity : accepted "assert(/a{3,2}/.test(\"aaa\"));" = false := by kernel_rfl

theorem excluded_unterminated : accepted "assert(/[ab/.test(\"a\"));" = false := by kernel_rfl

theorem excluded_alias : accepted "var match; match = /p/.exec(\"p\"); assert.sameValue(other[0], \"p\");" = false := by kernel_rfl

theorem excluded_shadow : accepted "var assert = /c/.exec(\"c\"); assert.sameValue(assert[0], \"c\");" = false := by kernel_rfl

theorem excluded_side : accepted "assert(/\\8/.test(load()));" = false := by kernel_rfl

theorem excluded_trailing : accepted "assert(/\\Q/.test(\"Q\")); run();" = false := by kernel_rfl

end JsProof.Test262.RegExpLegacyMatch.Boundary

#print axioms JsProof.Test262.RegExpLegacyMatch.Boundary.excluded_unicode
#print axioms JsProof.Test262.RegExpLegacyMatch.Boundary.excluded_sets
#print axioms JsProof.Test262.RegExpLegacyMatch.Boundary.excluded_descending
#print axioms JsProof.Test262.RegExpLegacyMatch.Boundary.excluded_early
#print axioms JsProof.Test262.RegExpLegacyMatch.Boundary.excluded_quantity
#print axioms JsProof.Test262.RegExpLegacyMatch.Boundary.excluded_unterminated
#print axioms JsProof.Test262.RegExpLegacyMatch.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpLegacyMatch.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpLegacyMatch.Boundary.excluded_side
#print axioms JsProof.Test262.RegExpLegacyMatch.Boundary.excluded_trailing
