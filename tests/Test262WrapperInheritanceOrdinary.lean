import Test262WrapperInheritance
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.WrapperInheritance.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := WrapperInheritance.lexAll s | none
  let c ← WrapperInheritance.parse ts
  return WrapperInheritance.check c

theorem distinct_boxes : checked r#"assert.sameValue((new Boolean(2)).hasOwnProperty("valueOf"),false);assert.sameValue((new Boolean(0)).valueOf,Boolean.prototype.valueOf);"# = some true := by kernel_rfl
theorem prototype_own : checked r#"assert.sameValue(Boolean.prototype.hasOwnProperty("constructor"),true);"# = some true := by kernel_rfl
theorem fresh_parent : checked r#"assert.sameValue(Object.getPrototypeOf(new Number(87)),Number.prototype);"# = some true := by kernel_rfl
theorem true_arity : checked r#"assert(Boolean.hasOwnProperty("length"));assert.sameValue(Boolean.length,1);"# = some true := by kernel_rfl
theorem function_parent : checked r#"assert(Function.prototype.isPrototypeOf(Boolean));"# = some true := by kernel_rfl
theorem object_parent : checked r#"assert(Object.prototype.isPrototypeOf(Number.prototype));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.WrapperInheritance.Ordinary.distinct_boxes
#print axioms JsProof.Test262.WrapperInheritance.Ordinary.prototype_own
#print axioms JsProof.Test262.WrapperInheritance.Ordinary.fresh_parent
#print axioms JsProof.Test262.WrapperInheritance.Ordinary.true_arity
#print axioms JsProof.Test262.WrapperInheritance.Ordinary.function_parent
#print axioms JsProof.Test262.WrapperInheritance.Ordinary.object_parent

end JsProof.Test262.WrapperInheritance.Ordinary
