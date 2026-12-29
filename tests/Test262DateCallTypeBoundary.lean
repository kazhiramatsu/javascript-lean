import Test262DateCallType
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateCallType.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateCallType.lexAll s | return false
  return (DateCallType.parse ts).isSome

theorem excluded_new_expression : admitted r#"assert.sameValue(typeof new Date(3), "string", "plain Date call");
"# = false := by kernel_rfl
theorem excluded_name : admitted r#"assert.sameValue(typeof Date(notDefined), "string", "plain Date call");
"# = false := by kernel_rfl
theorem excluded_effect : admitted r#"assert.sameValue(typeof Date(hook()), "string", "plain Date call");
"# = false := by kernel_rfl
theorem excluded_constant : admitted r#"assert.sameValue(typeof Date(Number.minimum), "string", "plain Date call");
"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"assert.sameValue(typeof Date(null), "string", "plain Date call");
Date();
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateCallType.Boundary.excluded_new_expression
#print axioms JsProof.Test262.DateCallType.Boundary.excluded_name
#print axioms JsProof.Test262.DateCallType.Boundary.excluded_effect
#print axioms JsProof.Test262.DateCallType.Boundary.excluded_constant
#print axioms JsProof.Test262.DateCallType.Boundary.excluded_trailing

end JsProof.Test262.DateCallType.Boundary
