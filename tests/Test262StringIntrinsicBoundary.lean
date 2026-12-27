import Test262StringIntrinsic
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringIntrinsic.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_probe_alone : accepted "assert.sameValue(isConstructor(String),true);" = false := by kernel_rfl

theorem excluded_direct : accepted "new String();" = false := by kernel_rfl

theorem excluded_call : accepted "assert.sameValue(isConstructor(String),true);String();" = false := by kernel_rfl

theorem excluded_other : accepted "assert.sameValue(isConstructor(Object),true);new String();" = false := by kernel_rfl

theorem excluded_wrapper : accepted "assert.sameValue(isConstructor(new String()),false);new String();" = false := by kernel_rfl

theorem excluded_target : accepted "assert.sameValue(isConstructor(String),true);new Boolean();" = false := by kernel_rfl

theorem excluded_gap : accepted "assert.sameValue(isConstructor(String),true);String=Object;new String();" = false := by kernel_rfl

end JsProof.Test262.StringIntrinsic.Boundary

#print axioms JsProof.Test262.StringIntrinsic.Boundary.excluded_probe_alone
#print axioms JsProof.Test262.StringIntrinsic.Boundary.excluded_direct
#print axioms JsProof.Test262.StringIntrinsic.Boundary.excluded_call
#print axioms JsProof.Test262.StringIntrinsic.Boundary.excluded_other
#print axioms JsProof.Test262.StringIntrinsic.Boundary.excluded_wrapper
#print axioms JsProof.Test262.StringIntrinsic.Boundary.excluded_target
#print axioms JsProof.Test262.StringIntrinsic.Boundary.excluded_gap
