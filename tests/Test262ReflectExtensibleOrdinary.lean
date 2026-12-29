import Test262ReflectExtensible
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReflectExtensible.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← ReflectExtensible.parse ts
  return ReflectExtensible.check m helper p

theorem post_trap : checked .both false r#"var q=new Proxy({},{preventExtensions:function(t){Object.preventExtensions(t);return true;}});assert.sameValue(Reflect.preventExtensions(q),true);"# = some true := by kernel_rfl
theorem refusal_side_effect : checked .both false r#"var q=new Proxy({},{preventExtensions:function(t){Object.preventExtensions(t);return false;}});assert.sameValue(Reflect.preventExtensions(q),false);"# = some true := by kernel_rfl
theorem liar_trap : checked .both false r#"var e=new Proxy({},{preventExtensions:function(){return true;}});assert.throws(TypeError,function(){Reflect.preventExtensions(e);});"# = some true := by kernel_rfl
theorem permanent : checked .both false r#"var box={};assert.sameValue(Reflect.preventExtensions(box),true);Reflect.preventExtensions(box);assert.throws(TypeError,function(){Object.setPrototypeOf(box,Array.prototype);});assert.throws(TypeError,function(){Object.defineProperty(box,"q",{});});assert.sameValue(Object.isExtensible(box),false);"# = some true := by kernel_rfl
theorem method_absence : checked .both false r#"assert.sameValue(Reflect.hasOwnProperty("apply"),true);assert.sameValue(Reflect.noSuchMethod,undefined);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ReflectExtensible.Ordinary.post_trap
#print axioms JsProof.Test262.ReflectExtensible.Ordinary.refusal_side_effect
#print axioms JsProof.Test262.ReflectExtensible.Ordinary.liar_trap
#print axioms JsProof.Test262.ReflectExtensible.Ordinary.permanent
#print axioms JsProof.Test262.ReflectExtensible.Ordinary.method_absence
end JsProof.Test262.ReflectExtensible.Ordinary
