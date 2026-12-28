import Test262ReflectExtensible
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReflectExtensible.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (ReflectExtensible.parse ts).isSome

theorem excluded_shadow_intrinsic : admitted r#"var q=new Proxy({},{preventExtensions:function(Object){Object.preventExtensions(t);return true;}});assert.sameValue(Reflect.preventExtensions(q),true);"# = false := by kernel_rfl
theorem excluded_wrong_param : admitted r#"var q=new Proxy({},{preventExtensions:function(arg){Object.preventExtensions(t);return true;}});assert.sameValue(Reflect.preventExtensions(q),true);"# = false := by kernel_rfl
theorem excluded_return_line : admitted r#"var q=new Proxy({},{preventExtensions:function(t){Object.preventExtensions(t);return
true;}});assert.sameValue(Reflect.preventExtensions(q),true);"# = false := by kernel_rfl
theorem excluded_inherited : admitted r#"assert.sameValue(Reflect.hasOwnProperty("apply"),true);assert.sameValue(Reflect.toString,undefined);"# = false := by kernel_rfl
theorem excluded_before : admitted r#"var box={};assert.sameValue(Reflect.preventExtensions(box),true);Reflect.preventExtensions(box);assert.throws(TypeError,function(){Object.setPrototypeOf(box,Object.prototype);});assert.throws(TypeError,function(){Object.defineProperty(box,"q",{});});assert.sameValue(Object.isExtensible(box),false);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assert.sameValue(Reflect.hasOwnProperty("apply"),true);assert.sameValue(Reflect.noSuchMethod,undefined);assert(false);"# = false := by kernel_rfl

#print axioms JsProof.Test262.ReflectExtensible.Boundary.excluded_shadow_intrinsic
#print axioms JsProof.Test262.ReflectExtensible.Boundary.excluded_wrong_param
#print axioms JsProof.Test262.ReflectExtensible.Boundary.excluded_return_line
#print axioms JsProof.Test262.ReflectExtensible.Boundary.excluded_inherited
#print axioms JsProof.Test262.ReflectExtensible.Boundary.excluded_before
#print axioms JsProof.Test262.ReflectExtensible.Boundary.excluded_extra
end JsProof.Test262.ReflectExtensible.Boundary
