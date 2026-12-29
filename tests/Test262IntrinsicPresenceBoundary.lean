import Test262IntrinsicPresence
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IntrinsicPresence.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IntrinsicPresence.lexAll s | return false
  return (IntrinsicPresence.parse ts).isSome

theorem excluded_alias_owner : admitted r#"var old = Date; assert.sameValue(old.prototype.hasOwnProperty('toString'), true);"# = false := by kernel_rfl
theorem excluded_fresh_instance : admitted r#"assert.sameValue((new Date()).hasOwnProperty('getTime'),false);"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"assert.sameValue(Date.prototype.hasOwnProperty('set'+'Time'),true);"# = false := by kernel_rfl
theorem excluded_hook : admitted r#"assert.sameValue(Date.prototype.hasOwnProperty({toString(){throw 1;}}),true);"# = false := by kernel_rfl
theorem excluded_trailing_script : admitted r#"assert.sameValue(Number.prototype.hasOwnProperty('toString'),true); 3;"# = false := by kernel_rfl
theorem excluded_not_boolean : admitted r#"assert.sameValue(Date.prototype.hasOwnProperty('getTime'),1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IntrinsicPresence.Boundary.excluded_alias_owner
#print axioms JsProof.Test262.IntrinsicPresence.Boundary.excluded_fresh_instance
#print axioms JsProof.Test262.IntrinsicPresence.Boundary.excluded_computed
#print axioms JsProof.Test262.IntrinsicPresence.Boundary.excluded_hook
#print axioms JsProof.Test262.IntrinsicPresence.Boundary.excluded_trailing_script
#print axioms JsProof.Test262.IntrinsicPresence.Boundary.excluded_not_boolean

end JsProof.Test262.IntrinsicPresence.Boundary
