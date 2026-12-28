import Test262RegExpFold
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFold.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_empty : accepted "/(?-:x)/;" = false := by kernel_rfl

theorem excluded_duplicate : accepted "/(?ii:x)/;" = false := by kernel_rfl

theorem excluded_conflict : accepted "/(?s-s:x)/;" = false := by kernel_rfl

theorem excluded_incompatible : accepted "/(?:y)/uv;" = false := by kernel_rfl

theorem excluded_escape_unit : accepted "/(?i:\\u{61})/;" = false := by kernel_rfl

theorem excluded_prop_units : accepted "/(?i:\\p{Lu})/;" = false := by kernel_rfl

theorem excluded_prop_unknown : accepted "/(?i:\\p{Ll})/u;" = false := by kernel_rfl

theorem excluded_short : accepted "/(?i:\\u041)/u;" = false := by kernel_rfl

theorem excluded_surrogate : accepted "/(?i:\\uD834)/u;" = false := by kernel_rfl

theorem excluded_nul_digit : accepted "/(?i:\\01)/u;" = false := by kernel_rfl

theorem excluded_subject : accepted "var r=/(?i:\\w)/u;assert(!r.test(\"\\u03a3\"));" = false := by kernel_rfl

theorem excluded_capturing : accepted "/(x)/u;" = false := by kernel_rfl

theorem excluded_choice : accepted "/(?:x|y)/u;" = false := by kernel_rfl

theorem excluded_rebound : accepted "var r=/x/;assert(r.test('x'));var r=/y/;assert(r.test('y'));" = false := by kernel_rfl

theorem excluded_scope : accepted "var r=/x/;assert(q.test('x'));" = false := by kernel_rfl

theorem excluded_tail : accepted "var r=/x/;assert(r.test('x'));call();" = false := by kernel_rfl

theorem excluded_helper : accepted "var assert=/x/;assert(assert.test('x'));" = false := by kernel_rfl

end JsProof.Test262.RegExpFold.Boundary

#print axioms JsProof.Test262.RegExpFold.Boundary.excluded_empty
#print axioms JsProof.Test262.RegExpFold.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpFold.Boundary.excluded_conflict
#print axioms JsProof.Test262.RegExpFold.Boundary.excluded_incompatible
#print axioms JsProof.Test262.RegExpFold.Boundary.excluded_escape_unit
#print axioms JsProof.Test262.RegExpFold.Boundary.excluded_prop_units
#print axioms JsProof.Test262.RegExpFold.Boundary.excluded_prop_unknown
#print axioms JsProof.Test262.RegExpFold.Boundary.excluded_short
#print axioms JsProof.Test262.RegExpFold.Boundary.excluded_surrogate
#print axioms JsProof.Test262.RegExpFold.Boundary.excluded_nul_digit
#print axioms JsProof.Test262.RegExpFold.Boundary.excluded_subject
#print axioms JsProof.Test262.RegExpFold.Boundary.excluded_capturing
#print axioms JsProof.Test262.RegExpFold.Boundary.excluded_choice
#print axioms JsProof.Test262.RegExpFold.Boundary.excluded_rebound
#print axioms JsProof.Test262.RegExpFold.Boundary.excluded_scope
#print axioms JsProof.Test262.RegExpFold.Boundary.excluded_tail
#print axioms JsProof.Test262.RegExpFold.Boundary.excluded_helper
