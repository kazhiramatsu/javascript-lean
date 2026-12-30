import Test262StringMethodArity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringMethodArity.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringMethodArity.lexAll s | none
  let c ← StringMethodArity.parse ts
  return StringMethodArity.check c

theorem wrapper_length : checked r#"assert.sameValue('abcdef'.includes.length,6,'arity');"# = some false := by kernel_rfl
theorem optional : checked r#"assert.sameValue('abc'.startsWith.length,2,'arity');"# = some false := by kernel_rfl
theorem negative_shape : checked r#"assert.sameValue('c'.slice.length,1,'arity');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringMethodArity.Wrong.wrapper_length
#print axioms JsProof.Test262.StringMethodArity.Wrong.optional
#print axioms JsProof.Test262.StringMethodArity.Wrong.negative_shape

end JsProof.Test262.StringMethodArity.Wrong
