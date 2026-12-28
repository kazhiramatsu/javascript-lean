import Test262RegExpCodePoint
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCodePoint.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_overflow : accepted "assert(/\\u{110000}/u.test(\"x\"));" = false := by kernel_rfl

theorem excluded_descending : accepted "assert(/[😀-A]/u.test(\"x\"));" = false := by kernel_rfl

theorem excluded_escape_endpoint : accepted "assert(/[\\D-A]/u.test(\"x\"));" = false := by kernel_rfl

theorem excluded_broken : accepted "assert(/\\uD83/u.test(\"x\"));" = false := by kernel_rfl

theorem excluded_empty_hex : accepted "assert(/\\u{}/u.test(\"x\"));" = false := by kernel_rfl

theorem excluded_nul_digit : accepted "assert(/\\03/u.test(\"\\x03\"));" = false := by kernel_rfl

theorem excluded_flag_pair : accepted "assert(/a/uv.test(\"a\"));" = false := by kernel_rfl

theorem excluded_fold_domain : accepted "assert(/\\u212A/iu.test(\"κ\"));" = false := by kernel_rfl

theorem excluded_nonliteral : accepted "assert(/a/u.test(get()));" = false := by kernel_rfl

theorem excluded_backref : accepted "assert(/(a)\\1/u.test(\"aa\"));" = false := by kernel_rfl

theorem excluded_suffix : accepted "assert(/x/u.test(\"x\")); fail();" = false := by kernel_rfl

end JsProof.Test262.RegExpCodePoint.Boundary

#print axioms JsProof.Test262.RegExpCodePoint.Boundary.excluded_overflow
#print axioms JsProof.Test262.RegExpCodePoint.Boundary.excluded_descending
#print axioms JsProof.Test262.RegExpCodePoint.Boundary.excluded_escape_endpoint
#print axioms JsProof.Test262.RegExpCodePoint.Boundary.excluded_broken
#print axioms JsProof.Test262.RegExpCodePoint.Boundary.excluded_empty_hex
#print axioms JsProof.Test262.RegExpCodePoint.Boundary.excluded_nul_digit
#print axioms JsProof.Test262.RegExpCodePoint.Boundary.excluded_flag_pair
#print axioms JsProof.Test262.RegExpCodePoint.Boundary.excluded_fold_domain
#print axioms JsProof.Test262.RegExpCodePoint.Boundary.excluded_nonliteral
#print axioms JsProof.Test262.RegExpCodePoint.Boundary.excluded_backref
#print axioms JsProof.Test262.RegExpCodePoint.Boundary.excluded_suffix
