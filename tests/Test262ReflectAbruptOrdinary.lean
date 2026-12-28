import Test262ReflectAbrupt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReflectAbrupt.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← ReflectAbrupt.parse ts
  return ReflectAbrupt.check m helper p

theorem rf_priority : checked .both false r#"var poison = { toString: function(){ throw new Test262Error(); } }; assert.throws(TypeError, function(){ Reflect.defineProperty(false, poison); });"# = some true := by kernel_rfl
theorem rf_key_first : checked .both false r#"var poison = { toString: function(){ throw new Test262Error(); } }; assert.throws(Test262Error, function(){ Reflect.defineProperty({}, poison); });"# = some true := by kernel_rfl
theorem rf_attributes : checked .both false r#"var opts = {}; Object.defineProperty(opts, 'configurable', {get: function(){ throw new Test262Error(); }}); assert.throws(Test262Error, function(){ Reflect.defineProperty({}, 'key', opts); });"# = some true := by kernel_rfl
theorem rf_symbols : checked .both false r#"assert.throws(TypeError, function(){ Reflect.deleteProperty(Symbol('x'), 'p'); });assert.throws(TypeError, function(){ Reflect.set(12n, 'z', 0); });"# = some true := by kernel_rfl
theorem rf_through_receiver : checked .both false r#"var parentObj = {}; Object.defineProperty(parentObj, 'q', { set: function(){ throw new Test262Error(); } }); var childObj = Object.create(parentObj); assert.throws(Test262Error, function(){ Reflect.set(childObj, 'q', 17, null); });"# = some true := by kernel_rfl
theorem rf_read_again : checked .both false r#"var parentObj = {}; Object.defineProperty(parentObj, 'q', { get: function(){ throw new Test262Error(); } }); var childObj = Object.create(parentObj); assert.throws(Test262Error, function(){ Reflect.get(childObj, 'q'); });assert.throws(Test262Error, function(){ Reflect.get(parentObj, 'q', undefined); });"# = some true := by kernel_rfl
theorem rf_define_trap : checked .both false r#"var raw = {}; var wrapped = new Proxy(raw, { defineProperty: function(){ throw new Test262Error(); } }); assert.throws(Test262Error, function(){ Reflect.defineProperty(wrapped, 'p', {}); });"# = some true := by kernel_rfl
theorem rf_inspect_trap : checked .both false r#"var raw = {}; var wrapped = new Proxy(raw, { getOwnPropertyDescriptor: function(){ throw new Test262Error(); } }); assert.throws(Test262Error, function(){ Reflect.getOwnPropertyDescriptor(wrapped, Symbol()); });"# = some true := by kernel_rfl
theorem rf_proto_trap : checked .both false r#"var raw = {}; var wrapped = new Proxy(raw, { getPrototypeOf: function(){ throw new Test262Error(); } }); assert.throws(Test262Error, function(){ Reflect.getPrototypeOf(wrapped); });"# = some true := by kernel_rfl
theorem rf_missing_attributes : checked .both false r#"assert.throws(TypeError, function(){ Reflect.defineProperty({}, 'x'); });"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ReflectAbrupt.Ordinary.rf_priority
#print axioms JsProof.Test262.ReflectAbrupt.Ordinary.rf_key_first
#print axioms JsProof.Test262.ReflectAbrupt.Ordinary.rf_attributes
#print axioms JsProof.Test262.ReflectAbrupt.Ordinary.rf_symbols
#print axioms JsProof.Test262.ReflectAbrupt.Ordinary.rf_through_receiver
#print axioms JsProof.Test262.ReflectAbrupt.Ordinary.rf_read_again
#print axioms JsProof.Test262.ReflectAbrupt.Ordinary.rf_define_trap
#print axioms JsProof.Test262.ReflectAbrupt.Ordinary.rf_inspect_trap
#print axioms JsProof.Test262.ReflectAbrupt.Ordinary.rf_proto_trap
#print axioms JsProof.Test262.ReflectAbrupt.Ordinary.rf_missing_attributes
end JsProof.Test262.ReflectAbrupt.Ordinary
