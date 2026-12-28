import Test262RegExpLegacyReuse
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyReuse.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_initial : accepted "let rx = /[\\\\j-n]/ assert(rx.test(\"\\\\\"))\nassert(!rx.test(\"a\"))\nassert(rx.test(\"k\"))" = false := by kernel_rfl

theorem excluded_gap : accepted "let rx = /[\\\\j-n]/\nassert(rx.test(\"\\\\\")) assert(!rx.test(\"a\"))\nassert(rx.test(\"k\"))" = false := by kernel_rfl

theorem excluded_inline : accepted "let rx = /[\\\\j-n]/ /*same*/ assert(rx.test(\"\\\\\"))\nassert(!rx.test(\"a\"))\nassert(rx.test(\"k\"))" = false := by kernel_rfl

theorem excluded_comment : accepted "let rx = /[\\\\j-n]/\nassert(rx.test(\"\\\\\")) /*same*/ assert(!rx.test(\"a\"))\nassert(rx.test(\"k\"))" = false := by kernel_rfl

theorem excluded_name : accepted "let rx = /[\\\\j-n]/\nassert(rx.test(\"\\\\\"))\nassert(!other.test(\"a\"))\nassert(rx.test(\"k\"))" = false := by kernel_rfl

theorem excluded_shadow : accepted "let assert = /[\\\\j-n]/\nassert(assert.test(\"\\\\\"))\nassert(!assert.test(\"a\"))\nassert(assert.test(\"k\"))" = false := by kernel_rfl

theorem excluded_reset : accepted "let rx = /[\\\\j-n]/\nassert(rx.test(\"\\\\\"))\nassert(!rx.test(\"a\"))\nassert(rx.test(\"k\"))\nrx.lastIndex=1;" = false := by kernel_rfl

theorem excluded_sticky : accepted "let rx = /[\\\\j-n]/y\nassert(rx.test(\"\\\\\"))\nassert(!rx.test(\"a\"))\nassert(rx.test(\"k\"))" = false := by kernel_rfl

end JsProof.Test262.RegExpLegacyReuse.Boundary

#print axioms JsProof.Test262.RegExpLegacyReuse.Boundary.excluded_initial
#print axioms JsProof.Test262.RegExpLegacyReuse.Boundary.excluded_gap
#print axioms JsProof.Test262.RegExpLegacyReuse.Boundary.excluded_inline
#print axioms JsProof.Test262.RegExpLegacyReuse.Boundary.excluded_comment
#print axioms JsProof.Test262.RegExpLegacyReuse.Boundary.excluded_name
#print axioms JsProof.Test262.RegExpLegacyReuse.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpLegacyReuse.Boundary.excluded_reset
#print axioms JsProof.Test262.RegExpLegacyReuse.Boundary.excluded_sticky
