import Test262RegExpBehind
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBehind.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_unknown : accepted "assert.sameValue(t.match(/(?=(b))(?<=\\1)/),null);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var assert=\"bb\";assert.sameValue(assert.match(/(?=(b))(?<=\\1)/),null);" = false := by kernel_rfl

theorem excluded_tilde : accepted "assert.sameValue(\"\".match(/(?<=([a-z]+)).\\1/),null);" = false := by kernel_rfl

theorem excluded_ref : accepted "assert.sameValue(\"\".match(/(?=(a))(?<=\\2)/),null);" = false := by kernel_rfl

theorem excluded_empty : accepted "assert.sameValue(\"\".match(/(?=())(?<=\\1)/),null);" = false := by kernel_rfl

theorem excluded_mode : accepted "assert.sameValue(\"\".match(/(?=(b))(?<=\\1)/g),null);" = false := by kernel_rfl

theorem excluded_lazy : accepted "assert.sameValue(\"\".match(/(?<=([a]+?)).\\1/),null);" = false := by kernel_rfl

theorem excluded_flag : accepted "assert.sameValue(\"\".match(/(?=(b))(?<=\\1)/ii),null);" = false := by kernel_rfl

theorem excluded_extra : accepted "assert.sameValue(\"\".match(/(?=(b))(?<=\\1)/),null); x();" = false := by kernel_rfl

theorem excluded_guessed : accepted "assert.sameValue(\"\".slice(2,3).match(/(?=(b))(?<=\\1)/),null);" = false := by kernel_rfl

theorem excluded_capture : accepted "assert.sameValue(\"\".match(/(?=(b))(?<=\\1)/)[2],\"a\");" = false := by kernel_rfl

theorem excluded_direction : accepted "assert.sameValue(\"\".match(/(?=(b))(?=\\1)/),null);" = false := by kernel_rfl

end JsProof.Test262.RegExpBehind.Boundary

#print axioms JsProof.Test262.RegExpBehind.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpBehind.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpBehind.Boundary.excluded_tilde
#print axioms JsProof.Test262.RegExpBehind.Boundary.excluded_ref
#print axioms JsProof.Test262.RegExpBehind.Boundary.excluded_empty
#print axioms JsProof.Test262.RegExpBehind.Boundary.excluded_mode
#print axioms JsProof.Test262.RegExpBehind.Boundary.excluded_lazy
#print axioms JsProof.Test262.RegExpBehind.Boundary.excluded_flag
#print axioms JsProof.Test262.RegExpBehind.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpBehind.Boundary.excluded_guessed
#print axioms JsProof.Test262.RegExpBehind.Boundary.excluded_capture
#print axioms JsProof.Test262.RegExpBehind.Boundary.excluded_direction
