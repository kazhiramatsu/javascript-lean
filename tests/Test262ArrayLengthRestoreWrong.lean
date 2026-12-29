import Test262ArrayLengthRestore
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayLengthRestore.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ArrayLengthRestore.lexAll s | none
  let c ← ArrayLengthRestore.parse ts
  return ArrayLengthRestore.check c

theorem old_length : checked r#"var keep; var list = [9, 7, 4, 5]; assert.throws(TypeError, function () { keep = Array.prototype.length; Array.prototype.length = 0; Object.defineProperty(list, "1", { configurable: false }); Object.defineProperty(list, "length", { value: 0 }); }); assert.sameValue(list.length, 4); assert.sameValue(Array.prototype.length, 0);"# = some false := by kernel_rfl
theorem requested_length : checked r#"var keep; var list = [9, 7, 4, 5]; assert.throws(TypeError, function () { keep = Array.prototype.length; Array.prototype.length = 0; Object.defineProperty(list, "1", { configurable: false }); Object.defineProperties(list, { length: { value: 0 } }); }); var saved = Object.getOwnPropertyDescriptor(list, "length"); assert.sameValue(saved.value, 0); assert(saved.writable); assert.sameValue(saved.enumerable, false); assert.sameValue(saved.configurable, false);"# = some false := by kernel_rfl
theorem changed_prototype : checked r#"var keep; var list = [9, 7, 4, 5]; assert.throws(TypeError, function () { keep = Array.prototype.length; Array.prototype.length = 0; Object.defineProperty(list, "1", { configurable: false }); Object.defineProperty(list, "length", { value: 1 }); }); assert.sameValue(list.length, 2); assert.sameValue(Array.prototype.length, 2);"# = some false := by kernel_rfl
theorem no_block : checked r#"var keep; var list = [9, 7, 4, 5]; assert.throws(TypeError, function () { keep = Array.prototype.length; Array.prototype.length = 0; Object.defineProperty(list, "1", { configurable: false }); Object.defineProperty(list, "length", { value: 2 }); }); assert.sameValue(list.length, 2); assert.sameValue(Array.prototype.length, 0);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArrayLengthRestore.Wrong.old_length
#print axioms JsProof.Test262.ArrayLengthRestore.Wrong.requested_length
#print axioms JsProof.Test262.ArrayLengthRestore.Wrong.changed_prototype
#print axioms JsProof.Test262.ArrayLengthRestore.Wrong.no_block

end JsProof.Test262.ArrayLengthRestore.Wrong
