import Test262WrapperInheritance
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.WrapperInheritance.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := WrapperInheritance.lexAll s | return false
  return (WrapperInheritance.parse ts).isSome

theorem excluded_foreign_ctor : admitted r#"assert.sameValue((new Boolean(2)).hasOwnProperty("valueOf"),false);assert.sameValue((new Number(0)).valueOf,Boolean.prototype.valueOf);"# = false := by kernel_rfl
theorem excluded_foreign_proto : admitted r#"assert.sameValue((new Boolean(2)).hasOwnProperty("valueOf"),false);assert.sameValue((new Boolean(0)).valueOf,Number.prototype.valueOf);"# = false := by kernel_rfl
theorem excluded_foreign_method : admitted r#"assert.sameValue((new Boolean(2)).hasOwnProperty("valueOf"),false);assert.sameValue((new Boolean(0)).toString,Boolean.prototype.valueOf);"# = false := by kernel_rfl
theorem excluded_bad_receiver : admitted r#"assert.sameValue((new Boolean(2)).hasOwnProperty("valueOf"),false);assert.sameValue((new Boolean(0))(),Boolean.prototype.valueOf);"# = false := by kernel_rfl
theorem excluded_changed_key : admitted r#"assert.sameValue((new Boolean(2)).hasOwnProperty("toString"),false);assert.sameValue((new Boolean(0)).valueOf,Boolean.prototype.valueOf);"# = false := by kernel_rfl
theorem excluded_stand_in : admitted r#"assert.sameValue(Object.getPrototypeOf(new Number(87)),Boolean.prototype);"# = false := by kernel_rfl
theorem excluded_doubled : admitted r#"assert.sameValue(Object.getPrototypeOf(new Number(87)),Number.prototype);assert.sameValue(Object.getPrototypeOf(new Number(87)),Number.prototype);"# = false := by kernel_rfl
theorem excluded_mixed : admitted r#"assert(Boolean.hasOwnProperty("length"));assert.sameValue(Number.length,1);"# = false := by kernel_rfl
theorem excluded_string_box : admitted r#"assert.sameValue((new String(2)).hasOwnProperty("valueOf"),false);assert.sameValue((new String(0)).valueOf,String.prototype.valueOf);"# = false := by kernel_rfl

#print axioms JsProof.Test262.WrapperInheritance.Boundary.excluded_foreign_ctor
#print axioms JsProof.Test262.WrapperInheritance.Boundary.excluded_foreign_proto
#print axioms JsProof.Test262.WrapperInheritance.Boundary.excluded_foreign_method
#print axioms JsProof.Test262.WrapperInheritance.Boundary.excluded_bad_receiver
#print axioms JsProof.Test262.WrapperInheritance.Boundary.excluded_changed_key
#print axioms JsProof.Test262.WrapperInheritance.Boundary.excluded_stand_in
#print axioms JsProof.Test262.WrapperInheritance.Boundary.excluded_doubled
#print axioms JsProof.Test262.WrapperInheritance.Boundary.excluded_mixed
#print axioms JsProof.Test262.WrapperInheritance.Boundary.excluded_string_box

end JsProof.Test262.WrapperInheritance.Boundary
