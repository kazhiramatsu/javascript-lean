import Test262ReflectData
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReflectData.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (ReflectData.parse ts).isSome

theorem excluded_shadow : admitted r#"var original = {score: 12}; var Reflect = {score: 15}; var ok = Reflect.set(original, 'score', 44, Reflect); assert.sameValue(ok, true);assert.sameValue(original.score, 12);assert.sameValue(Reflect.score, 44);"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"var x = {}; Reflect.preventExtensions(x); assert.sameValue(Reflect.readExtensible(x), false);assert.sameValue(Reflect.preventExtensions(x), true);"# = false := by kernel_rfl
theorem excluded_side_effect : admitted r#"var original = {score: 12}; var view = {score: 15}; var ok = Reflect.set(original, 'score', bump(), view); assert.sameValue(ok, true);assert.sameValue(original.score, 12);assert.sameValue(view.score, 44);"# = false := by kernel_rfl
theorem excluded_proxy : admitted r#"var original = new Proxy({}, {}); var view = {score: 15}; var ok = Reflect.set(original, 'score', 44, view); assert.sameValue(ok, true);assert.sameValue(original.score, 12);assert.sameValue(view.score, 44);"# = false := by kernel_rfl
theorem excluded_asi : admitted r#"var parentObj = {}; Object.defineProperty(parentObj, 'read', { get: function(){ return
this.label; } }); var child = Object.create(parentObj); var receiver = { label: 31 }; assert.sameValue(Reflect.get(child,'read',receiver), 31);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var target = {}; var setter = function() {}; var via = {}; Object.defineProperty(via, 'field', {set:setter}); assert.sameValue(Reflect.set(target,'field',2,via), false);assert.sameValue(Object.getOwnPropertyDescriptor(via,'field').set, setter);debugger;"# = false := by kernel_rfl

#print axioms JsProof.Test262.ReflectData.Boundary.excluded_shadow
#print axioms JsProof.Test262.ReflectData.Boundary.excluded_unknown
#print axioms JsProof.Test262.ReflectData.Boundary.excluded_side_effect
#print axioms JsProof.Test262.ReflectData.Boundary.excluded_proxy
#print axioms JsProof.Test262.ReflectData.Boundary.excluded_asi
#print axioms JsProof.Test262.ReflectData.Boundary.excluded_trailing
end JsProof.Test262.ReflectData.Boundary
