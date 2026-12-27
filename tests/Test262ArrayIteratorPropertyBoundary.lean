import Test262ArrayIteratorProperty
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayIteratorProperty.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_mismatch : accepted "var proto=Object.getPrototypeOf([][Symbol.iterator]());assert.sameValue('Array Iterator',proto[Symbol.toStringTag],'own');verifyProperty(Object,Symbol.toStringTag,{configurable:true,enumerable:false,writable:false});" = false := by kernel_rfl

theorem excluded_wrong_key : accepted "var proto=Object.getPrototypeOf([][Symbol.iterator]());assert.sameValue('Array Iterator',proto[Symbol.toStringTag],'own');verifyProperty(proto,Symbol.iterator,{configurable:true,enumerable:false,writable:false});" = false := by kernel_rfl

theorem excluded_duplicate : accepted "var proto=Object.getPrototypeOf([][Symbol.iterator]());assert.sameValue('Array Iterator',proto[Symbol.toStringTag],'own');verifyProperty(proto,Symbol.toStringTag,{configurable:true,configurable:false,enumerable:false,writable:false});" = false := by kernel_rfl

theorem excluded_trailing : accepted "var proto=Object.getPrototypeOf([][Symbol.iterator]());assert.sameValue('Array Iterator',proto[Symbol.toStringTag],'own');verifyProperty(proto,Symbol.toStringTag,{configurable:true,enumerable:false,writable:false});assert(false);" = false := by kernel_rfl

end JsProof.Test262.ArrayIteratorProperty.Boundary

#print axioms JsProof.Test262.ArrayIteratorProperty.Boundary.excluded_mismatch
#print axioms JsProof.Test262.ArrayIteratorProperty.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.ArrayIteratorProperty.Boundary.excluded_duplicate
#print axioms JsProof.Test262.ArrayIteratorProperty.Boundary.excluded_trailing
