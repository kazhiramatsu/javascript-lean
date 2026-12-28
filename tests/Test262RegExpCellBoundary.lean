import Test262RegExpCell
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCell.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_unbound : accepted "assert(q.test(\"x\"));" = false := by kernel_rfl

theorem excluded_shadow : accepted "var assert=/x/; assert(assert.test(\"x\"));" = false := by kernel_rfl

theorem excluded_forward : accepted "assert(q.test(\"x\")); var q=/x/;" = false := by kernel_rfl

theorem excluded_mismatch : accepted "var re=/x/u; assert(rx.test(\"x\"));" = false := by kernel_rfl

theorem excluded_second : accepted "var re=/x/;var re=/x/;" = false := by kernel_rfl

theorem excluded_dynamic : accepted "var q=/x/;q=new RegExp(\"a\");" = false := by kernel_rfl

theorem excluded_miss_truth : accepted "assert(/x/u.exec(\"a\"),null);" = false := by kernel_rfl

theorem excluded_aliased : accepted "var q=/x/; q=q;" = false := by kernel_rfl

theorem excluded_expression : accepted "var q=/x/; q.lastIndex=foo();" = false := by kernel_rfl

theorem excluded_suffix : accepted "var q=/x/;assert(q.test(\"x\"));bad();" = false := by kernel_rfl

end JsProof.Test262.RegExpCell.Boundary

#print axioms JsProof.Test262.RegExpCell.Boundary.excluded_unbound
#print axioms JsProof.Test262.RegExpCell.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCell.Boundary.excluded_forward
#print axioms JsProof.Test262.RegExpCell.Boundary.excluded_mismatch
#print axioms JsProof.Test262.RegExpCell.Boundary.excluded_second
#print axioms JsProof.Test262.RegExpCell.Boundary.excluded_dynamic
#print axioms JsProof.Test262.RegExpCell.Boundary.excluded_miss_truth
#print axioms JsProof.Test262.RegExpCell.Boundary.excluded_aliased
#print axioms JsProof.Test262.RegExpCell.Boundary.excluded_expression
#print axioms JsProof.Test262.RegExpCell.Boundary.excluded_suffix
