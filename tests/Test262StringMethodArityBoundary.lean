import Test262StringMethodArity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringMethodArity.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringMethodArity.lexAll s | return false
  return (StringMethodArity.parse ts).isSome

theorem excluded_constructor : admitted r#"assert.sameValue('z'.constructor.length,1,'arity');"# = false := by kernel_rfl
theorem excluded_length_self : admitted r#"assert.sameValue('x'.length.length,1,'arity');"# = false := by kernel_rfl
theorem excluded_foreign : admitted r#"assert.sameValue(instance.includes.length,1,'arity');"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"assert.sameValue(''.at.length,1,'arity');assert(false);"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringMethodArity.Boundary.excluded_constructor
#print axioms JsProof.Test262.StringMethodArity.Boundary.excluded_length_self
#print axioms JsProof.Test262.StringMethodArity.Boundary.excluded_foreign
#print axioms JsProof.Test262.StringMethodArity.Boundary.excluded_suffix

end JsProof.Test262.StringMethodArity.Boundary
