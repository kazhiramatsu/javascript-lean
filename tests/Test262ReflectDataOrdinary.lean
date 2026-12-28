import Test262ReflectData
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReflectData.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← ReflectData.parse ts
  return ReflectData.check m helper p

theorem rd_set_receiver : checked .both false r#"var original = {score: 12}; var view = {score: 15}; var ok = Reflect.set(original, 'score', 44, view); assert.sameValue(ok, true);assert.sameValue(original.score, 12);assert.sameValue(view.score, 44);"# = some true := by kernel_rfl
theorem rd_unboxed : checked .both false r#"var subject = { a: 25 }; var text = 'foo'; assert.sameValue(Reflect.set(subject,'a',7,text), false);assert.sameValue(text.hasOwnProperty('a'), false);"# = some true := by kernel_rfl
theorem rd_getter : checked .both false r#"var parentObj = {}; Object.defineProperty(parentObj, 'read', { get: function(){ return this.label; } }); var child = Object.create(parentObj); var receiver = { label: 31 }; assert.sameValue(Reflect.get(child,'read',receiver), 31);"# = some true := by kernel_rfl
theorem rd_symbol : checked .both false r#"var first = Symbol('x'); var second = Symbol('x'); var data = {}; data[first] = 17; assert.sameValue(Reflect.has(data,second), false);assert.sameValue(Reflect.get(data,first), 17);"# = some true := by kernel_rfl
theorem rd_inherited : checked .both false r#"var base = {score: 6}; var child = Object.create(base); assert.sameValue(Reflect.has(child,'score'), true);assert.sameValue(Reflect.getOwnPropertyDescriptor(child,'score'), undefined);"# = some true := by kernel_rfl
theorem rd_locked : checked .both false r#"var bag = { a: 1 }; Object.freeze(bag); assert.sameValue(Reflect.deleteProperty(bag,'a'), false);"# = some true := by kernel_rfl
theorem rd_empty : checked .both false r#"var target = {}; var setter = function() {}; var via = {}; Object.defineProperty(via, 'field', {set:setter}); assert.sameValue(Reflect.set(target,'field',2,via), false);assert.sameValue(Object.getOwnPropertyDescriptor(via,'field').set, setter);"# = some true := by kernel_rfl
theorem rd_prevent : checked .both false r#"var x = {}; Reflect.preventExtensions(x); assert.sameValue(Reflect.isExtensible(x), false);assert.sameValue(Reflect.preventExtensions(x), true);"# = some true := by kernel_rfl
theorem rd_redeclare : checked .both false r#"var dest = {}; var ok = Reflect.set(dest, 'n', 29); var ok = Reflect.set(dest, 'n', 30); assert.sameValue(dest.n, 30);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ReflectData.Ordinary.rd_set_receiver
#print axioms JsProof.Test262.ReflectData.Ordinary.rd_unboxed
#print axioms JsProof.Test262.ReflectData.Ordinary.rd_getter
#print axioms JsProof.Test262.ReflectData.Ordinary.rd_symbol
#print axioms JsProof.Test262.ReflectData.Ordinary.rd_inherited
#print axioms JsProof.Test262.ReflectData.Ordinary.rd_locked
#print axioms JsProof.Test262.ReflectData.Ordinary.rd_empty
#print axioms JsProof.Test262.ReflectData.Ordinary.rd_prevent
#print axioms JsProof.Test262.ReflectData.Ordinary.rd_redeclare
end JsProof.Test262.ReflectData.Ordinary
