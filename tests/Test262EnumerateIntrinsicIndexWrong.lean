import Test262EnumerateIntrinsicIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateIntrinsicIndex.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := EnumerateIntrinsicIndex.lexAll s | none
  let c ← EnumerateIntrinsicIndex.parse ts
  return EnumerateIntrinsicIndex.check c

theorem prototype_only : checked r#"var keys=Object.getOwnPropertyNames(Object); assert(keys.indexOf("length") > -1, "arity"); assert(keys.indexOf("propertyIsEnumerable") > -1); assert(keys.indexOf("defineProperties") > -1);"# = some false := by kernel_rfl
theorem absent_method : checked r#"var keys=Object.getOwnPropertyNames(Object); assert(keys.indexOf("length") > -1, "arity"); assert(keys.indexOf("is") > -1); assert(keys.indexOf("unknownMethod") > -1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateIntrinsicIndex.Wrong.prototype_only
#print axioms JsProof.Test262.EnumerateIntrinsicIndex.Wrong.absent_method

end JsProof.Test262.EnumerateIntrinsicIndex.Wrong
