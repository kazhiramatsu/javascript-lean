import Test262ReflectData
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReflectData.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← ReflectData.parse ts
  return ReflectData.check m helper p

theorem rd_different : checked .both false r#"var original = {score: 12}; var view = {score: 15}; var ok = Reflect.set(original, 'score', 44, view); assert.sameValue(original.score, 44);"# = some false := by kernel_rfl
theorem rd_symbol_alias : checked .both false r#"var first = Symbol('x'); var second = Symbol('x'); var data = {}; data[first] = 17; assert.sameValue(Reflect.get(data,second), 17);"# = some false := by kernel_rfl
theorem rd_receiver_expectation : checked .both false r#"var parentObj = {}; Object.defineProperty(parentObj, 'read', { get: function(){ return this.label; } }); var child = Object.create(parentObj); var receiver = { label: 31 }; assert.sameValue(Reflect.get(child,'read',receiver), undefined);"# = some false := by kernel_rfl
theorem rd_assign : checked .both false r#"var subject = { a: 25 }; var text = 'foo'; assert.sameValue(Reflect.set(subject,'a',7,text), true);"# = some false := by kernel_rfl
theorem rd_delete : checked .both false r#"var bag = { a: 1 }; Object.freeze(bag); assert.sameValue(Reflect.deleteProperty(bag,'a'), true);"# = some false := by kernel_rfl
theorem rd_parent_own : checked .both false r#"var base = {score: 6}; var child = Object.create(base); assert.sameValue(Reflect.has(child,'score'), false);"# = some false := by kernel_rfl
theorem rd_attribute_mismatch : checked .both true r#"var dest = {}; var ok = Reflect.set(dest, 'n', 29); verifyProperty(dest, 'n', { value:29, enumerable:true, configurable:true, writable:false });"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ReflectData.Wrong.rd_different
#print axioms JsProof.Test262.ReflectData.Wrong.rd_symbol_alias
#print axioms JsProof.Test262.ReflectData.Wrong.rd_receiver_expectation
#print axioms JsProof.Test262.ReflectData.Wrong.rd_assign
#print axioms JsProof.Test262.ReflectData.Wrong.rd_delete
#print axioms JsProof.Test262.ReflectData.Wrong.rd_parent_own
#print axioms JsProof.Test262.ReflectData.Wrong.rd_attribute_mismatch
end JsProof.Test262.ReflectData.Wrong
