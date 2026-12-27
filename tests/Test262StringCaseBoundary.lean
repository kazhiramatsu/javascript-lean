import Test262StringCase
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCase.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_method : accepted "assert.sameValue('a'.toLocaleUpperCase(),'A');" = false := by kernel_rfl

theorem excluded_alias : accepted "var word='A';assert.sameValue(word.toLowerCase(),'a');" = false := by kernel_rfl

theorem excluded_unterminated : accepted "assert.sameValue('a'.toUpperCase(),'A')" = false := by kernel_rfl

theorem excluded_trailing : accepted "assert.sameValue('a'.toUpperCase(),'A');throw 1;" = false := by kernel_rfl

theorem excluded_template : accepted "assert.sameValue(`a`.toUpperCase(),'A');" = false := by kernel_rfl

theorem excluded_args : accepted "assert.sameValue('a'.toUpperCase()(0),'A');" = false := by kernel_rfl

theorem excluded_side_effect : accepted "assert.sameValue('a'.toUpperCase(),'A',observe());" = false := by kernel_rfl

theorem excluded_broken : accepted "assert.sameValue('a'.toUpperCase(),'A');/*" = false := by kernel_rfl

theorem excluded_cross : accepted "assert.sameValue('a'.toUpperCase(),'A');// throw 1;" = false := by kernel_rfl

end JsProof.Test262.StringCase.Boundary

#print axioms JsProof.Test262.StringCase.Boundary.excluded_method
#print axioms JsProof.Test262.StringCase.Boundary.excluded_alias
#print axioms JsProof.Test262.StringCase.Boundary.excluded_unterminated
#print axioms JsProof.Test262.StringCase.Boundary.excluded_trailing
#print axioms JsProof.Test262.StringCase.Boundary.excluded_template
#print axioms JsProof.Test262.StringCase.Boundary.excluded_args
#print axioms JsProof.Test262.StringCase.Boundary.excluded_side_effect
#print axioms JsProof.Test262.StringCase.Boundary.excluded_broken
#print axioms JsProof.Test262.StringCase.Boundary.excluded_cross
