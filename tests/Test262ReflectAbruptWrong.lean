import Test262ReflectAbrupt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReflectAbrupt.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← ReflectAbrupt.parse ts
  return ReflectAbrupt.check m helper p

theorem rf_wrong_priority : checked .both false r#"var poison = { toString: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function(){ Reflect.get(12, poison); });"# = some false := by kernel_rfl
theorem rf_attributes_first : checked .both false r#"var poison = { toString: function(){ throw new Test262Error(); } }; assert.throws(TypeError, function(){ Reflect.defineProperty({}, poison); });"# = some false := by kernel_rfl
theorem rf_ordinary_success : checked .both false r#"assert.throws(TypeError, function(){ Reflect.isExtensible({}); });"# = some false := by kernel_rfl
theorem rf_ordinary_fail : checked .both false r#"assert.throws(TypeError, function(){ Reflect.set({}, 'x', 12, null); });"# = some false := by kernel_rfl
theorem rf_trap_skipped : checked .both false r#"var raw = {}; var wrapped = new Proxy(raw, { has: function(){ throw new Test262Error(); } }); assert.throws(TypeError, function(){ Reflect.has(wrapped, 'x'); });"# = some false := by kernel_rfl
theorem rf_trap_mismatch : checked .both false r#"var raw = {}; var wrapped = new Proxy(raw, { get: function(){ throw new Test262Error(); } }); assert.throws(Test262Error, function(){ Reflect.deleteProperty(wrapped, 'x'); });"# = some false := by kernel_rfl
theorem rf_setter_read : checked .both false r#"var parentObj = {}; Object.defineProperty(parentObj, 'q', { set: function(){ throw new Test262Error(); } }); var childObj = Object.create(parentObj); assert.throws(Test262Error, function(){ Reflect.get(childObj, 'q'); });"# = some false := by kernel_rfl
theorem rf_attrs_missing : checked .both false r#"assert.throws(Test262Error, function(){ Reflect.defineProperty({}, 'x'); });"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ReflectAbrupt.Wrong.rf_wrong_priority
#print axioms JsProof.Test262.ReflectAbrupt.Wrong.rf_attributes_first
#print axioms JsProof.Test262.ReflectAbrupt.Wrong.rf_ordinary_success
#print axioms JsProof.Test262.ReflectAbrupt.Wrong.rf_ordinary_fail
#print axioms JsProof.Test262.ReflectAbrupt.Wrong.rf_trap_skipped
#print axioms JsProof.Test262.ReflectAbrupt.Wrong.rf_trap_mismatch
#print axioms JsProof.Test262.ReflectAbrupt.Wrong.rf_setter_read
#print axioms JsProof.Test262.ReflectAbrupt.Wrong.rf_attrs_missing
end JsProof.Test262.ReflectAbrupt.Wrong
