import Test262ArgumentParamShadow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentParamShadow.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ArgumentParamShadow.lexAll s | return false
  return (ArgumentParamShadow.parse ts).isSome

theorem excluded_strict : admitted r#"'use strict';function separate(h=()=>arguments){var arguments=8;assert.sameValue(arguments,8);assert.sameValue(arguments===h(),false);}separate();"# = false := by kernel_rfl
theorem excluded_arrow : admitted r#"function separate(h=()
=>arguments){var arguments=8;assert.sameValue(arguments,8);assert.sameValue(arguments===h(),false);}separate();"# = false := by kernel_rfl
theorem excluded_call : admitted r#"function separate(h=()=>arguments){var arguments=8;assert.sameValue(arguments,8);assert.sameValue(arguments===h(),false);}separate(1);"# = false := by kernel_rfl
theorem excluded_formal : admitted r#"function separate(arguments=()=>arguments){var arguments=8;assert.sameValue(arguments,8);assert.sameValue(arguments===h(),false);}separate();"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function assert(h=()=>arguments){var arguments=8;assert.sameValue(arguments,8);assert.sameValue(arguments===h(),false);}assert();"# = false := by kernel_rfl
theorem excluded_double : admitted r#"function separate(h=()=>arguments){var arguments=8;assert.sameValue(arguments,8);assert.sameValue(arguments===h(),false);}separate();function separate(h=()=>arguments){var arguments=8;assert.sameValue(arguments,8);assert.sameValue(arguments===h(),false);}separate();"# = false := by kernel_rfl
theorem excluded_expr : admitted r#"function separate(h=function(){return arguments;}){var arguments=8;assert.sameValue(arguments,8);assert.sameValue(arguments===h(),false);}separate();"# = false := by kernel_rfl
theorem excluded_prebound : admitted r#"function separate(h=()=>arguments){let arguments=8;assert.sameValue(arguments,8);assert.sameValue(arguments===h(),false);}separate();"# = false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentParamShadow.Boundary.excluded_strict
#print axioms JsProof.Test262.ArgumentParamShadow.Boundary.excluded_arrow
#print axioms JsProof.Test262.ArgumentParamShadow.Boundary.excluded_call
#print axioms JsProof.Test262.ArgumentParamShadow.Boundary.excluded_formal
#print axioms JsProof.Test262.ArgumentParamShadow.Boundary.excluded_shadow
#print axioms JsProof.Test262.ArgumentParamShadow.Boundary.excluded_double
#print axioms JsProof.Test262.ArgumentParamShadow.Boundary.excluded_expr
#print axioms JsProof.Test262.ArgumentParamShadow.Boundary.excluded_prebound

end JsProof.Test262.ArgumentParamShadow.Boundary
