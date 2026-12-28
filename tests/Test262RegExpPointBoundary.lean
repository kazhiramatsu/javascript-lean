import Test262RegExpPoint
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpPoint.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_unprotected : accepted "assert(/\\-/u.test(\"-\"));" = false := by kernel_rfl

theorem excluded_colon : accepted "assert(/[\\:]/u.test(\":\"));" = false := by kernel_rfl

theorem excluded_letter : accepted "assert(/[\\k]/u.test(\"k\"));" = false := by kernel_rfl

theorem excluded_word : accepted "assert(/\\b/u.test(\"e\"));" = false := by kernel_rfl

theorem excluded_sticky : accepted "assert(/[\\u1fd3]/iy.test(\"\\u0390\"));" = false := by kernel_rfl

theorem excluded_unused : accepted "assert(/[\\u1fd3]/iuv.test(\"\\u0390\"));" = false := by kernel_rfl

theorem excluded_unknown_fold : accepted "assert(/[\\u0041]/iu.test(\"a\"));" = false := by kernel_rfl

theorem excluded_fold_interval : accepted "assert(/[\\u0390-\\u03b0]/iu.test(\"\\u1fd3\"));" = false := by kernel_rfl

theorem excluded_descending : accepted "assert(/[A-\\b]/u.test(\"A\"));" = false := by kernel_rfl

theorem excluded_extra : accepted "assert(/[\\bA]/u.test(\"A\"));" = false := by kernel_rfl

theorem excluded_not_quoted : accepted "assert(/[\\b]/u.test(arg));" = false := by kernel_rfl

theorem excluded_function_body : accepted "assert(/[\\b]/u.test(\"\\b\"),call());" = false := by kernel_rfl

theorem excluded_missing : accepted "assert(/[\\b]/u.test(\"\\b\"));unknown" = false := by kernel_rfl

end JsProof.Test262.RegExpPoint.Boundary

#print axioms JsProof.Test262.RegExpPoint.Boundary.excluded_unprotected
#print axioms JsProof.Test262.RegExpPoint.Boundary.excluded_colon
#print axioms JsProof.Test262.RegExpPoint.Boundary.excluded_letter
#print axioms JsProof.Test262.RegExpPoint.Boundary.excluded_word
#print axioms JsProof.Test262.RegExpPoint.Boundary.excluded_sticky
#print axioms JsProof.Test262.RegExpPoint.Boundary.excluded_unused
#print axioms JsProof.Test262.RegExpPoint.Boundary.excluded_unknown_fold
#print axioms JsProof.Test262.RegExpPoint.Boundary.excluded_fold_interval
#print axioms JsProof.Test262.RegExpPoint.Boundary.excluded_descending
#print axioms JsProof.Test262.RegExpPoint.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpPoint.Boundary.excluded_not_quoted
#print axioms JsProof.Test262.RegExpPoint.Boundary.excluded_function_body
#print axioms JsProof.Test262.RegExpPoint.Boundary.excluded_missing
