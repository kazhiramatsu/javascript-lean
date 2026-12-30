import Test262StringMethodArity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringMethodArity.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringMethodArity.lexAll s | none
  let c ← StringMethodArity.parse ts
  return StringMethodArity.check c

theorem empty_text : checked r#"assert.sameValue(''.includes.length,1,'arity');"# = some true := by kernel_rfl
theorem span : checked r#"assert.sameValue('abc'.substring.length,2,'arity');"# = some true := by kernel_rfl
theorem split_surrogate : checked r#"assert.sameValue('\uD800'.at.length,1,'arity');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringMethodArity.Ordinary.empty_text
#print axioms JsProof.Test262.StringMethodArity.Ordinary.span
#print axioms JsProof.Test262.StringMethodArity.Ordinary.split_surrogate

end JsProof.Test262.StringMethodArity.Ordinary
