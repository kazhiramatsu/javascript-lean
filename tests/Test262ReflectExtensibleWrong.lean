import Test262ReflectExtensible
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReflectExtensible.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← ReflectExtensible.parse ts
  return ReflectExtensible.check m helper p

theorem wrong_refusal : checked .both false r#"var q=new Proxy({},{preventExtensions:function(t){Object.preventExtensions(t);return false;}});assert.sameValue(Reflect.preventExtensions(q),true);"# = some false := by kernel_rfl
theorem wrong_trap : checked .both false r#"var e=new Proxy({},{preventExtensions:function(){return false;}});assert.throws(TypeError,function(){Reflect.preventExtensions(e);});"# = some false := by kernel_rfl
theorem still_open : checked .both false r#"var box={};assert.sameValue(Reflect.preventExtensions(box),true);Reflect.preventExtensions(box);assert.throws(TypeError,function(){Object.setPrototypeOf(box,Array.prototype);});assert.throws(TypeError,function(){Object.defineProperty(box,"q",{});});assert.sameValue(Object.isExtensible(box),true);"# = some false := by kernel_rfl
theorem method_present : checked .both false r#"assert.sameValue(Reflect.hasOwnProperty("apply"),true);assert.sameValue(Reflect.getPrototypeOf,undefined);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ReflectExtensible.Wrong.wrong_refusal
#print axioms JsProof.Test262.ReflectExtensible.Wrong.wrong_trap
#print axioms JsProof.Test262.ReflectExtensible.Wrong.still_open
#print axioms JsProof.Test262.ReflectExtensible.Wrong.method_present
end JsProof.Test262.ReflectExtensible.Wrong
