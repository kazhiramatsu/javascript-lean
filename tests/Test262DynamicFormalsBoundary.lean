import Test262DynamicFormals
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DynamicFormals.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DynamicFormals.lexAll s | return false
  let some p := DynamicFormals.parse ts | return false
  return (DynamicFormals.readSource (Objects.DynamicFunction.separate p.strings)).isSome

theorem excluded_escape : admitted r#"Function("eval","'use\\x20strict';");"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"Function("e"+"val","return;");"# = false := by kernel_rfl
theorem excluded_punctuation : admitted r#"Function("aa; bb","return;");"# = false := by kernel_rfl
theorem excluded_reserved : admitted r#"Function("class","return;");"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"Function("x","return;");later();"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Function=Function("x","return;");"# = false := by kernel_rfl
theorem excluded_envelope : admitted r#"assert.throws(TypeError,function(){Function("eval","return;");});"# = false := by kernel_rfl

#print axioms JsProof.Test262.DynamicFormals.Boundary.excluded_escape
#print axioms JsProof.Test262.DynamicFormals.Boundary.excluded_computed
#print axioms JsProof.Test262.DynamicFormals.Boundary.excluded_punctuation
#print axioms JsProof.Test262.DynamicFormals.Boundary.excluded_reserved
#print axioms JsProof.Test262.DynamicFormals.Boundary.excluded_trailing
#print axioms JsProof.Test262.DynamicFormals.Boundary.excluded_shadow
#print axioms JsProof.Test262.DynamicFormals.Boundary.excluded_envelope

end JsProof.Test262.DynamicFormals.Boundary
