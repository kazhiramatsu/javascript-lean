import Test262RegExpBirth
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBirth.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_duplicate : accepted "var bound = /a/gig;\nif (bound.global !== true) { throw new Test262Error(\"observed \" + (bound.global)); }" = false := by kernel_rfl

theorem excluded_line : accepted "var bound = /a/gi;\nif (bound.global !== true) { throw\r\nnew Test262Error(\"observed \" + (bound.global)); }" = false := by kernel_rfl

theorem excluded_shadow : accepted "var RegExp = /a/gi;\nif (RegExp.global !== true) { throw new Test262Error(\"observed \" + (RegExp.global)); }" = false := by kernel_rfl

theorem excluded_source : accepted "var bound = /a/gi;\nif (other.global !== true) { throw new Test262Error(\"observed \" + (bound.global)); }" = false := by kernel_rfl

theorem excluded_message : accepted "var bound = /a/gi;\nif (bound.global !== true) { throw new Test262Error(\"observed \" + (bound.sticky)); }" = false := by kernel_rfl

theorem excluded_operator : accepted "var bound = /a/gi;\nif (bound.global != true) { throw new Test262Error(\"observed \" + (bound.global)); }" = false := by kernel_rfl

theorem excluded_suffix : accepted "var bound = /a/gi;\nif (bound.global !== true) { throw new Test262Error(\"observed \" + (bound.global)); }\nassert(false);" = false := by kernel_rfl

theorem excluded_unknown : accepted "var bound = /a/gi;\nif (bound.flags !== true) { throw new Test262Error(\"observed \" + (bound.flags)); }" = false := by kernel_rfl

theorem excluded_identity : accepted "var left = /a/; var right = /a/;\nassert.notSameValue(left,left,\"separate\");" = false := by kernel_rfl

theorem excluded_alias : accepted "var right = /a/; var right = /a/;\nassert.notSameValue(right,right,\"separate\");" = false := by kernel_rfl

theorem excluded_diagnostic : accepted "if ((/x/ instanceof Object) !== true) { throw new Test262Error(\"actual \" + ((/b/ instanceof Object))); }" = false := by kernel_rfl

theorem excluded_instance : accepted "if ((/b/ in Object) !== true) { throw new Test262Error(\"actual \" + ((/b/ in Object))); }" = false := by kernel_rfl

end JsProof.Test262.RegExpBirth.Boundary

#print axioms JsProof.Test262.RegExpBirth.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpBirth.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpBirth.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpBirth.Boundary.excluded_source
#print axioms JsProof.Test262.RegExpBirth.Boundary.excluded_message
#print axioms JsProof.Test262.RegExpBirth.Boundary.excluded_operator
#print axioms JsProof.Test262.RegExpBirth.Boundary.excluded_suffix
#print axioms JsProof.Test262.RegExpBirth.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpBirth.Boundary.excluded_identity
#print axioms JsProof.Test262.RegExpBirth.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpBirth.Boundary.excluded_diagnostic
#print axioms JsProof.Test262.RegExpBirth.Boundary.excluded_instance
