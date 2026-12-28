import Test262RegExpDot
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpDot.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_third_literal : accepted "for(let rx of [/^.$/m,/^.$/s,/^.$/u]){assert(rx.test(\"a\"));}" = false := by kernel_rfl

theorem excluded_shadow : accepted "for(let assert of [/^.$/m,/^.$/s]){assert(assert.test(\"a\"));}" = false := by kernel_rfl

theorem excluded_unknown_variable : accepted "for(let rx of [/^.$/m,/^.$/s]){assert(missing.test(\"a\"));}" = false := by kernel_rfl

theorem excluded_unsupported_body : accepted "for(let rx of [/^.$/m,/^.$/s]){rx.lastIndex=1;assert(rx.test(\"a\"));}" = false := by kernel_rfl

theorem excluded_duplicate_flag : accepted "for(let rx of [/^.$/mm,/^.$/]){assert(rx.test(\"a\"));}" = false := by kernel_rfl

theorem excluded_stateful : accepted "for(let rx of [/^.$/m,/^.$/g]){assert(rx.test(\"a\"));}" = false := by kernel_rfl

theorem excluded_missing_anchor : accepted "for(let rx of [/.$/m,/^.$/s]){assert(rx.test(\"a\"));}" = false := by kernel_rfl

theorem excluded_too_wide : accepted "for(let rx of [/^.$/m,/^.$/]){assert(!rx.test(\"ab\"));}" = false := by kernel_rfl

theorem excluded_truncated : accepted "for(let rx of [/^.$/m,/^.$/s]){assert(rx.test(\"a\"));" = false := by kernel_rfl

theorem excluded_no_subject : accepted "for(let rx of [/^.$/m,/^.$/]){assert(!rx.test(\"\"));}" = false := by kernel_rfl

theorem excluded_tail : accepted "for(let rx of [/^.$/m,/^.$/s]){assert(rx.test(\"a\"));}throw null;" = false := by kernel_rfl

theorem excluded_empty : accepted "for(let rx of [/^.$/m,/^.$/]){}" = false := by kernel_rfl

end JsProof.Test262.RegExpDot.Boundary

#print axioms JsProof.Test262.RegExpDot.Boundary.excluded_third_literal
#print axioms JsProof.Test262.RegExpDot.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpDot.Boundary.excluded_unknown_variable
#print axioms JsProof.Test262.RegExpDot.Boundary.excluded_unsupported_body
#print axioms JsProof.Test262.RegExpDot.Boundary.excluded_duplicate_flag
#print axioms JsProof.Test262.RegExpDot.Boundary.excluded_stateful
#print axioms JsProof.Test262.RegExpDot.Boundary.excluded_missing_anchor
#print axioms JsProof.Test262.RegExpDot.Boundary.excluded_too_wide
#print axioms JsProof.Test262.RegExpDot.Boundary.excluded_truncated
#print axioms JsProof.Test262.RegExpDot.Boundary.excluded_no_subject
#print axioms JsProof.Test262.RegExpDot.Boundary.excluded_tail
#print axioms JsProof.Test262.RegExpDot.Boundary.excluded_empty
