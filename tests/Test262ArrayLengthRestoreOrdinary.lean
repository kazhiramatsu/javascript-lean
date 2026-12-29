import Test262ArrayLengthRestore
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayLengthRestore.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ArrayLengthRestore.lexAll s | none
  let c ← ArrayLengthRestore.parse ts
  return ArrayLengthRestore.check c

theorem higher_deleted : checked r#"var keep; var list = [9, 7, 4, 5]; assert.throws(TypeError, function () { keep = Array.prototype.length; Array.prototype.length = 0; Object.defineProperty(list, "1", { configurable: false }); Object.defineProperty(list, "length", { value: 0 }); }); assert.sameValue(list.length, 2); assert.sameValue(Array.prototype.length, 0);"# = some true := by kernel_rfl
theorem saved_flags : checked r#"var keep; var list = [9, 7, 4, 5]; assert.throws(TypeError, function () { keep = Array.prototype.length; Array.prototype.length = 0; Object.defineProperty(list, "1", { configurable: false }); Object.defineProperties(list, { length: { value: 1 } }); }); var saved = Object.getOwnPropertyDescriptor(list, "length"); assert.sameValue(saved.value, 2); assert(saved.writable); assert.sameValue(saved.enumerable, false); assert.sameValue(saved.configurable, false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ArrayLengthRestore.Ordinary.higher_deleted
#print axioms JsProof.Test262.ArrayLengthRestore.Ordinary.saved_flags

end JsProof.Test262.ArrayLengthRestore.Ordinary
