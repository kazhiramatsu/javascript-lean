import Test262RegExpTextSeparator
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpTextSeparator.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_flags : accepted "assert.compareArray(\"b\".split(/.*?/u), [\"b\"]);" = false := by kernel_rfl

theorem excluded_borrowed : accepted "assert.compareArray(\"b\".match(/.*?/), [\"b\"]);" = false := by kernel_rfl

theorem excluded_tail : accepted "assert.compareArray(\"b\".split(/.*?/), [\"b\"]);\nvoid 0;" = false := by kernel_rfl

theorem excluded_shadow : accepted "var assert;\nassert.compareArray(\"b\".split(/.*?/), [\"b\"]);" = false := by kernel_rfl

theorem excluded_elision : accepted "assert.compareArray(\"b\".split(/.*?/), [,\"b\"]);" = false := by kernel_rfl

theorem excluded_dynamic : accepted "assert.compareArray(\"b\".split(/.*?/), [f()]);" = false := by kernel_rfl

theorem excluded_length : accepted "assert.sameValue(\"b\".split(/.*?/), [\"b\"]);" = false := by kernel_rfl

theorem excluded_line : accepted "assert.compareArray(\"b\".split(/.\n*?/), [\"b\"]);" = false := by kernel_rfl

theorem excluded_limit : accepted "assert.compareArray(\"b\".split(/.*?/, 1), [\"b\"]);" = false := by kernel_rfl

theorem excluded_replaced : accepted "check(\"b\".split(/.*?/), [\"b\"]);" = false := by kernel_rfl

end JsProof.Test262.RegExpTextSeparator.Boundary

#print axioms JsProof.Test262.RegExpTextSeparator.Boundary.excluded_flags
#print axioms JsProof.Test262.RegExpTextSeparator.Boundary.excluded_borrowed
#print axioms JsProof.Test262.RegExpTextSeparator.Boundary.excluded_tail
#print axioms JsProof.Test262.RegExpTextSeparator.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpTextSeparator.Boundary.excluded_elision
#print axioms JsProof.Test262.RegExpTextSeparator.Boundary.excluded_dynamic
#print axioms JsProof.Test262.RegExpTextSeparator.Boundary.excluded_length
#print axioms JsProof.Test262.RegExpTextSeparator.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpTextSeparator.Boundary.excluded_limit
#print axioms JsProof.Test262.RegExpTextSeparator.Boundary.excluded_replaced
