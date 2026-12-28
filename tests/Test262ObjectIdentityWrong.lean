import Test262ObjectIdentity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ObjectIdentity.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← ObjectIdentity.parse ts
  return ObjectIdentity.check m helper p

theorem wrong_alias : checked .both false r#"var obj={};assert.sameValue(Object.is(obj,Object(obj)),false);"# = some false := by kernel_rfl
theorem wrong_symbol : checked .both false r#"assert.sameValue(Object.is(Symbol('n'),Symbol('n')),true);"# = some false := by kernel_rfl
theorem wrong_zero : checked .both false r#"assert.sameValue(Object.is(0,-0),true);"# = some false := by kernel_rfl
theorem wrong_nan : checked .both false r#"assert.sameValue(Object.is(NaN,NaN),false);"# = some false := by kernel_rfl
theorem wrong_box : checked .both false r#"assert.sameValue(Object.is(new Object('q'),Object('q')),true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ObjectIdentity.Wrong.wrong_alias
#print axioms JsProof.Test262.ObjectIdentity.Wrong.wrong_symbol
#print axioms JsProof.Test262.ObjectIdentity.Wrong.wrong_zero
#print axioms JsProof.Test262.ObjectIdentity.Wrong.wrong_nan
#print axioms JsProof.Test262.ObjectIdentity.Wrong.wrong_box
end JsProof.Test262.ObjectIdentity.Wrong
