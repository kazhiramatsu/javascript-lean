import Test262RegExpLink
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLink.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_missing : accepted "assert(/\\k<unknown>(?<label>y)/u.test(\"y\"));" = false := by kernel_rfl

theorem excluded_duplicate : accepted "assert(/(?<x>a)(?<x>b)\\k<x>/u.test(\"abb\"));" = false := by kernel_rfl

theorem excluded_out_of_range : accepted "assert(/\\2(a)/u.test(\"a\"));" = false := by kernel_rfl

theorem excluded_decimal_tail : accepted "assert(/(a)\\12/u.test(\"aa\"));" = false := by kernel_rfl

theorem excluded_zero : accepted "assert(/(a)\\0/u.test(\"a\\x00\"));" = false := by kernel_rfl

theorem excluded_malformed : accepted "assert(/\\k<a(a)/u.test(\"a\"));" = false := by kernel_rfl

theorem excluded_case_fold : accepted "assert(/(a)\\1/iu.test(\"aA\"));" = false := by kernel_rfl

theorem excluded_multiple : accepted "assert(/(ab)\\1/.test(\"abab\"));" = false := by kernel_rfl

theorem excluded_nested : accepted "assert(/((a))\\1/.test(\"aa\"));" = false := by kernel_rfl

theorem excluded_unread : accepted "assert(/(.)\\1/u.test(\"xx\")); extra();" = false := by kernel_rfl

end JsProof.Test262.RegExpLink.Boundary

#print axioms JsProof.Test262.RegExpLink.Boundary.excluded_missing
#print axioms JsProof.Test262.RegExpLink.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpLink.Boundary.excluded_out_of_range
#print axioms JsProof.Test262.RegExpLink.Boundary.excluded_decimal_tail
#print axioms JsProof.Test262.RegExpLink.Boundary.excluded_zero
#print axioms JsProof.Test262.RegExpLink.Boundary.excluded_malformed
#print axioms JsProof.Test262.RegExpLink.Boundary.excluded_case_fold
#print axioms JsProof.Test262.RegExpLink.Boundary.excluded_multiple
#print axioms JsProof.Test262.RegExpLink.Boundary.excluded_nested
#print axioms JsProof.Test262.RegExpLink.Boundary.excluded_unread
