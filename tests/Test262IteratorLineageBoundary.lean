import Test262IteratorLineage
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorLineage.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_alias : accepted "var owner=Object.getPrototypeOf('xy'[Symbol.iterator]());var owner=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));assert.sameValue(Object.getPrototypeOf(owner),base,'shared');" = false := by kernel_rfl

theorem excluded_wrong_argument : accepted "var owner=Object.getPrototypeOf('xy'[Symbol.iterator]());var base=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));assert.sameValue(Object.getPrototypeOf(base),base,'shared');" = false := by kernel_rfl

theorem excluded_foreign : accepted "var owner=Object.getPrototypeOf('xy'[Symbol.iterator]());var base=Object.getPrototypeOf(Object.getPrototypeOf([null][Symbol.iterator]()));assert.sameValue(Object.getPrototypeOf(owner),base,'shared');" = false := by kernel_rfl

theorem excluded_method : accepted "var owner=Object.getPrototypeOf('xy'[Symbol.matchAll]());var base=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));assert.sameValue(Object.getPrototypeOf(owner),base,'shared');" = false := by kernel_rfl

theorem excluded_shadow : accepted "var Object=Object.getPrototypeOf('xy'[Symbol.iterator]());var base=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));assert.sameValue(Object.getPrototypeOf(owner),base,'shared');" = false := by kernel_rfl

theorem excluded_trailing : accepted "var owner=Object.getPrototypeOf('xy'[Symbol.iterator]());var base=Object.getPrototypeOf(Object.getPrototypeOf([][Symbol.iterator]()));assert.sameValue(Object.getPrototypeOf(owner),base,'shared');assert(false);" = false := by kernel_rfl

end JsProof.Test262.IteratorLineage.Boundary

#print axioms JsProof.Test262.IteratorLineage.Boundary.excluded_alias
#print axioms JsProof.Test262.IteratorLineage.Boundary.excluded_wrong_argument
#print axioms JsProof.Test262.IteratorLineage.Boundary.excluded_foreign
#print axioms JsProof.Test262.IteratorLineage.Boundary.excluded_method
#print axioms JsProof.Test262.IteratorLineage.Boundary.excluded_shadow
#print axioms JsProof.Test262.IteratorLineage.Boundary.excluded_trailing
