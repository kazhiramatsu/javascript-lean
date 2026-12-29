import Test262PrototypeAttributes
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeAttributes.Helper

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← PrototypeAttributes.parse ts
  return PrototypeAttributes.check m helper p

theorem slot_flags : checked .both true r#"var meta=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__');assert.sameValue(meta.value,undefined);assert.sameValue(typeof meta.get,'function');verifyProperty(Object.prototype,'__proto__',{configurable:true,enumerable:false});"# = some true := by kernel_rfl
theorem method_name : checked .both true r#"var meta=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__');verifyProperty(meta.set,'name',{value:'set __proto__',writable:false,configurable:true});"# = some true := by kernel_rfl
theorem zero_getter : checked .both true r#"var meta=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__');verifyProperty(meta.get,'length',{value:0,enumerable:false,configurable:true});"# = some true := by kernel_rfl
theorem one_setter : checked .both true r#"var meta=Object.getOwnPropertyDescriptor(Object.prototype,'__proto__');verifyProperty(meta.set,'length',{writable:false,value:1});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.PrototypeAttributes.Helper.slot_flags
#print axioms JsProof.Test262.PrototypeAttributes.Helper.method_name
#print axioms JsProof.Test262.PrototypeAttributes.Helper.zero_getter
#print axioms JsProof.Test262.PrototypeAttributes.Helper.one_setter
end JsProof.Test262.PrototypeAttributes.Helper
