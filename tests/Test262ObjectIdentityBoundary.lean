import Test262ObjectIdentity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ObjectIdentity.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (ObjectIdentity.parse ts).isSome

theorem excluded_prototype : admitted r#"assert.sameValue(Object.is(Object.prototype,{}),true);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Object={};assert.sameValue(Object.is(NaN,NaN),true);assert.sameValue(Object.is(+0,-0),false);assert.sameValue(Object.is(0n,0),false);"# = false := by kernel_rfl
theorem excluded_conversion : admitted r#"assert.sameValue(Object.is(String({}),''),true);"# = false := by kernel_rfl
theorem excluded_new_symbol : admitted r#"assert.sameValue(Object.is(new Symbol(),{}),true);"# = false := by kernel_rfl
theorem excluded_reference_get : admitted r#"assert.sameValue(Object.is(obj.value,true),true);"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"assert.sameValue(Object.is(NaN,NaN),true);assert.sameValue(Object.is(+0,-0),false);assert.sameValue(Object.is(0n,0),false);effect();"# = false := by kernel_rfl

#print axioms JsProof.Test262.ObjectIdentity.Boundary.excluded_prototype
#print axioms JsProof.Test262.ObjectIdentity.Boundary.excluded_shadow
#print axioms JsProof.Test262.ObjectIdentity.Boundary.excluded_conversion
#print axioms JsProof.Test262.ObjectIdentity.Boundary.excluded_new_symbol
#print axioms JsProof.Test262.ObjectIdentity.Boundary.excluded_reference_get
#print axioms JsProof.Test262.ObjectIdentity.Boundary.excluded_tail
end JsProof.Test262.ObjectIdentity.Boundary
