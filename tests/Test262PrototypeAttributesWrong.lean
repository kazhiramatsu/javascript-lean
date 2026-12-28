import Test262PrototypeAttributes
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeAttributes.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← PrototypeAttributes.parse ts
  return PrototypeAttributes.check m helper p

theorem wrong_prefix : checked .both true r#"var meta=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__');verifyProperty(meta.get,'name',{value:'set __proto__'});"# = some false := by kernel_rfl
theorem wrong_flag : checked .both true r#"var meta=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__');verifyProperty(Object.prototype,'__proto__',{enumerable:true});"# = some false := by kernel_rfl
theorem wrong_length : checked .both true r#"var meta=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__');verifyProperty(meta.set,'length',{value:2});"# = some false := by kernel_rfl
theorem wrong_type : checked .both true r#"var meta=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__');assert.sameValue(typeof meta.set,'object');verifyProperty(meta.get,'length',{value:0});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeAttributes.Wrong.wrong_prefix
#print axioms JsProof.Test262.PrototypeAttributes.Wrong.wrong_flag
#print axioms JsProof.Test262.PrototypeAttributes.Wrong.wrong_length
#print axioms JsProof.Test262.PrototypeAttributes.Wrong.wrong_type
end JsProof.Test262.PrototypeAttributes.Wrong
