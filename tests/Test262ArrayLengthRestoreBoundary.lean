import Test262ArrayLengthRestore
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayLengthRestore.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ArrayLengthRestore.lexAll s | return false
  return (ArrayLengthRestore.parse ts).isSome

theorem excluded_not_index : admitted r#"var keep; var list = [9, 7, 4, 5]; assert.throws(TypeError, function () { keep = Array.prototype.length; Array.prototype.length = 0; Object.defineProperty(list, "01", { configurable: false }); Object.defineProperty(list, "length", { value: 1 }); }); assert.sameValue(list.length, 2); assert.sameValue(Array.prototype.length, 0);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var keep; var arguments = [9, 7, 4, 5]; assert.throws(TypeError, function () { keep = Array.prototype.length; Array.prototype.length = 0; Object.defineProperty(arguments, "1", { configurable: false }); Object.defineProperty(arguments, "length", { value: 1 }); }); assert.sameValue(arguments.length, 2); assert.sameValue(Array.prototype.length, 0);"# = false := by kernel_rfl
theorem excluded_aliased : admitted r#"var list; var list = [9, 7, 4, 5]; assert.throws(TypeError, function () { list = Array.prototype.length; Array.prototype.length = 0; Object.defineProperty(list, "1", { configurable: false }); Object.defineProperty(list, "length", { value: 1 }); }); assert.sameValue(list.length, 2); assert.sameValue(Array.prototype.length, 0);"# = false := by kernel_rfl

#print axioms JsProof.Test262.ArrayLengthRestore.Boundary.excluded_not_index
#print axioms JsProof.Test262.ArrayLengthRestore.Boundary.excluded_shadow
#print axioms JsProof.Test262.ArrayLengthRestore.Boundary.excluded_aliased

end JsProof.Test262.ArrayLengthRestore.Boundary
