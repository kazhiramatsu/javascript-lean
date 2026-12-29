import Test262ReflectData
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ReflectData.Compare

private def observedArray (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← ReflectData.parse ts
  return ReflectData.checkWith .both .compare p

theorem rd_getter_order : observedArray r#"var rec = {}; var read = function() {}; Object.defineProperty(rec, 'data', {get:read, configurable:true}); var shape = Reflect.getOwnPropertyDescriptor(rec, 'data'); assert.compareArray(Object.getOwnPropertyNames(shape), ['get', 'set', 'enumerable', 'configurable']); assert.sameValue(shape.get,read);"# = some true := by kernel_rfl
theorem rd_data_order : observedArray r#"var rec = {width: 5}; var shape = Reflect.getOwnPropertyDescriptor(rec, 'width'); assert.compareArray(Object.getOwnPropertyNames(shape), ['value','writable','enumerable','configurable']);"# = some true := by kernel_rfl
theorem rd_wrong_order : observedArray r#"var rec = {}; var read = function() {}; Object.defineProperty(rec, 'data', {get:read, configurable:true}); var shape = Reflect.getOwnPropertyDescriptor(rec, 'data'); assert.compareArray(Object.getOwnPropertyNames(shape), ['set', 'get', 'enumerable', 'configurable']); assert.sameValue(shape.get,read);"# = some false := by kernel_rfl
theorem rd_extra_name : observedArray r#"var rec = {width: 5}; var shape = Reflect.getOwnPropertyDescriptor(rec, 'width'); assert.compareArray(Object.getOwnPropertyNames(shape), ['value','get','writable','enumerable','configurable']);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ReflectData.Compare.rd_getter_order
#print axioms JsProof.Test262.ReflectData.Compare.rd_data_order
#print axioms JsProof.Test262.ReflectData.Compare.rd_wrong_order
#print axioms JsProof.Test262.ReflectData.Compare.rd_extra_name
end JsProof.Test262.ReflectData.Compare
