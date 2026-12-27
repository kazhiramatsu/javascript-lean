import Test262ArrayIteratorTag
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayIteratorTag.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_proto : accepted "var proto=Object.getPrototypeOf([][Symbol.iterator]());assert.sameValue('Array Iterator',Object[Symbol.toStringTag],'own');" = false := by kernel_rfl

theorem excluded_key : accepted "var proto=Object.getPrototypeOf([][Symbol.iterator]());assert.sameValue('Array Iterator',proto['Symbol.toStringTag'],'own');" = false := by kernel_rfl

theorem excluded_shadow : accepted "var Object=[][Symbol.iterator]();assert.sameValue('[object Array Iterator]',Object.prototype.toString.call(first),'inherited');" = false := by kernel_rfl

theorem excluded_wrong_call : accepted "var first=[][Symbol.iterator]();assert.sameValue('[object Array Iterator]',Object.prototype.toString.call([]),'inherited');" = false := by kernel_rfl

theorem excluded_trailing : accepted "var first=[][Symbol.iterator]();assert.sameValue('[object Array Iterator]',Object.prototype.toString.call(first),'inherited');assert(false);" = false := by kernel_rfl

end JsProof.Test262.ArrayIteratorTag.Boundary

#print axioms JsProof.Test262.ArrayIteratorTag.Boundary.excluded_proto
#print axioms JsProof.Test262.ArrayIteratorTag.Boundary.excluded_key
#print axioms JsProof.Test262.ArrayIteratorTag.Boundary.excluded_shadow
#print axioms JsProof.Test262.ArrayIteratorTag.Boundary.excluded_wrong_call
#print axioms JsProof.Test262.ArrayIteratorTag.Boundary.excluded_trailing
