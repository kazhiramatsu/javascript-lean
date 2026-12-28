import Test262RegExpDelimiter
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDelimiter.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_dangling : accepted "assert(/x\\/.test(\"x\"));" = false := by kernel_rfl

theorem excluded_incomplete : accepted "assert(/[\\]/.test(\"]\"));" = false := by kernel_rfl

theorem excluded_mismatch : accepted "assert(/(\\/.test(\"/\"));" = false := by kernel_rfl

theorem excluded_line : accepted "assert(/x\ny/.test('x'));" = false := by kernel_rfl

theorem excluded_quoted_line : accepted "assert(/x\\\ry/.test('x'));" = false := by kernel_rfl

theorem excluded_bad_class : accepted "assert(/[x/.test('x'));" = false := by kernel_rfl

theorem excluded_bad_range : accepted "assert(/[A-\\b]/.test(\"A\"));" = false := by kernel_rfl

theorem excluded_unicode : accepted "assert(/[\\b]/u.test(\"\\b\"));" = false := by kernel_rfl

theorem excluded_digit : accepted "assert(/[\\01]/.test(\"1\"));" = false := by kernel_rfl

theorem excluded_braces : accepted "assert(/[\\u{61}]/.test(\"a\"));" = false := by kernel_rfl

theorem excluded_property : accepted "assert(/[\\p{Lu}]/.test(\"a\"));" = false := by kernel_rfl

theorem excluded_duplicate : accepted "assert(/a\\/x/gg.test(\"a/x\"));" = false := by kernel_rfl

theorem excluded_after : accepted "assert(/a\\/x/.test(\"a/x\"));second();" = false := by kernel_rfl

theorem excluded_comment : accepted "assert(/[/]/.test(\"/\"));/*" = false := by kernel_rfl

theorem excluded_division : accepted "assert(2/[x]/.test('x'));" = false := by kernel_rfl

theorem excluded_result : accepted "var y=/\\//.test(\"/\");assert(q);" = false := by kernel_rfl

end JsProof.Test262.RegExpDelimiter.Boundary

#print axioms JsProof.Test262.RegExpDelimiter.Boundary.excluded_dangling
#print axioms JsProof.Test262.RegExpDelimiter.Boundary.excluded_incomplete
#print axioms JsProof.Test262.RegExpDelimiter.Boundary.excluded_mismatch
#print axioms JsProof.Test262.RegExpDelimiter.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpDelimiter.Boundary.excluded_quoted_line
#print axioms JsProof.Test262.RegExpDelimiter.Boundary.excluded_bad_class
#print axioms JsProof.Test262.RegExpDelimiter.Boundary.excluded_bad_range
#print axioms JsProof.Test262.RegExpDelimiter.Boundary.excluded_unicode
#print axioms JsProof.Test262.RegExpDelimiter.Boundary.excluded_digit
#print axioms JsProof.Test262.RegExpDelimiter.Boundary.excluded_braces
#print axioms JsProof.Test262.RegExpDelimiter.Boundary.excluded_property
#print axioms JsProof.Test262.RegExpDelimiter.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpDelimiter.Boundary.excluded_after
#print axioms JsProof.Test262.RegExpDelimiter.Boundary.excluded_comment
#print axioms JsProof.Test262.RegExpDelimiter.Boundary.excluded_division
#print axioms JsProof.Test262.RegExpDelimiter.Boundary.excluded_result
