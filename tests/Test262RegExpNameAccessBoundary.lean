import Test262RegExpNameAccess
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNameAccess.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_invalid : accepted "assert.sameValue(\"x\", /(?<😌>x)/u.exec(\"axc\").groups.a);" = false := by kernel_rfl

theorem excluded_digit : accepted "assert.sameValue(\"x\", /(?<𝟮>x)/u.exec(\"axc\").groups.a);" = false := by kernel_rfl

theorem excluded_empty : accepted "assert.sameValue(\"x\", /(?<>x)/u.exec(\"axc\").groups.a);" = false := by kernel_rfl

theorem excluded_escape : accepted "assert.sameValue(\"x\", /(?<\\u{110000}>x)/u.exec(\"axc\").groups.a);" = false := by kernel_rfl

theorem excluded_property : accepted "assert.sameValue(\"x\", /(?<a>x)/u.exec(\"axc\").groups.\\uD801\\uDC28);" = false := by kernel_rfl

theorem excluded_broken : accepted "assert.sameValue(\"x\", /(?<a>x)/u.exec(\"axc\").groups.\\u200d);" = false := by kernel_rfl

theorem excluded_quoted : accepted "assert.sameValue(\"x\", /(?<x>x)/u.exec(\"axc\").groups.\"x\");" = false := by kernel_rfl

theorem excluded_slash : accepted "assert.sameValue(\"x\", /(?<x>\\/)/u.exec(\"axc\").groups.x);" = false := by kernel_rfl

theorem excluded_newline : accepted "assert.sameValue(\"x\", /(?<x>\n)/u.exec(\"axc\").groups.x);" = false := by kernel_rfl

theorem excluded_flags : accepted "assert.sameValue(\"x\", /(?<x>x)/uy.exec(\"axc\").groups.x);" = false := by kernel_rfl

theorem excluded_repeat : accepted "assert.sameValue(\"x\", /(?<x>x+)/u.exec(\"axc\").groups.x);" = false := by kernel_rfl

theorem excluded_shadow : accepted "let RegExp;assert.sameValue(\"x\", /(?<x>x)/u.exec(\"axc\").groups.x);" = false := by kernel_rfl

theorem excluded_message : accepted "assert.sameValue(\"x\", /(?<x>x)/u.exec(\"axc\").groups.x, x());" = false := by kernel_rfl

theorem excluded_after : accepted "assert.sameValue(\"x\", /(?<x>x)/u.exec(\"axc\").groups.x); effect();" = false := by kernel_rfl

end JsProof.Test262.RegExpNameAccess.Boundary

#print axioms JsProof.Test262.RegExpNameAccess.Boundary.excluded_invalid
#print axioms JsProof.Test262.RegExpNameAccess.Boundary.excluded_digit
#print axioms JsProof.Test262.RegExpNameAccess.Boundary.excluded_empty
#print axioms JsProof.Test262.RegExpNameAccess.Boundary.excluded_escape
#print axioms JsProof.Test262.RegExpNameAccess.Boundary.excluded_property
#print axioms JsProof.Test262.RegExpNameAccess.Boundary.excluded_broken
#print axioms JsProof.Test262.RegExpNameAccess.Boundary.excluded_quoted
#print axioms JsProof.Test262.RegExpNameAccess.Boundary.excluded_slash
#print axioms JsProof.Test262.RegExpNameAccess.Boundary.excluded_newline
#print axioms JsProof.Test262.RegExpNameAccess.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpNameAccess.Boundary.excluded_repeat
#print axioms JsProof.Test262.RegExpNameAccess.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpNameAccess.Boundary.excluded_message
#print axioms JsProof.Test262.RegExpNameAccess.Boundary.excluded_after
