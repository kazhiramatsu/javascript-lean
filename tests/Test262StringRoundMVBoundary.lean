import Test262StringRoundMV
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringRoundMV.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_long_method : accepted "assert.sameValue(String.prototype.substring.call(1),'1');" = false := by kernel_rfl

theorem excluded_loan : accepted "assert.sameValue(String.prototype.trim.apply(123), '123');" = false := by kernel_rfl

theorem excluded_indirect : accepted "assert.sameValue(String.prototype.trim.call(n), '2');" = false := by kernel_rfl

theorem excluded_invalid_octal : accepted "assert.sameValue(String.prototype.trim.call(09), '9');" = false := by kernel_rfl

theorem excluded_bigint : accepted "assert.sameValue(String.prototype.trim.call(9n), '9');" = false := by kernel_rfl

theorem excluded_increment : accepted "assert.sameValue(String.prototype.trim.call(++1), '1');" = false := by kernel_rfl

theorem excluded_computed : accepted "assert.sameValue(String.prototype.trim.call(4+5), '9');" = false := by kernel_rfl

theorem excluded_extra : accepted "assert.sameValue(String.prototype.trim.call(9, alert()), '9');" = false := by kernel_rfl

theorem excluded_dynamic : accepted "assert.sameValue(String.prototype.trim.call(1), '1', f());" = false := by kernel_rfl

theorem excluded_missing : accepted "assert.sameValue(String.prototype.trim.call(1), '1'); x();" = false := by kernel_rfl

end JsProof.Test262.StringRoundMV.Boundary

#print axioms JsProof.Test262.StringRoundMV.Boundary.excluded_long_method
#print axioms JsProof.Test262.StringRoundMV.Boundary.excluded_loan
#print axioms JsProof.Test262.StringRoundMV.Boundary.excluded_indirect
#print axioms JsProof.Test262.StringRoundMV.Boundary.excluded_invalid_octal
#print axioms JsProof.Test262.StringRoundMV.Boundary.excluded_bigint
#print axioms JsProof.Test262.StringRoundMV.Boundary.excluded_increment
#print axioms JsProof.Test262.StringRoundMV.Boundary.excluded_computed
#print axioms JsProof.Test262.StringRoundMV.Boundary.excluded_extra
#print axioms JsProof.Test262.StringRoundMV.Boundary.excluded_dynamic
#print axioms JsProof.Test262.StringRoundMV.Boundary.excluded_missing
