import Test262DatePrototypeRoot
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DatePrototypeRoot.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DatePrototypeRoot.lexAll s | return false
  return (DatePrototypeRoot.parse ts).isSome

theorem excluded_substitute : admitted r#"assert.sameValue( Date.prototype instanceof Object,false );
assert.sameValue(Date.prototype.__proto__,Object.prototype );"# = false := by kernel_rfl
theorem excluded_lookup : admitted r#"assert.sameValue( Date.prototype instanceof Date,false );
assert.sameValue(Date.prototype.constructor,Object.prototype );"# = false := by kernel_rfl
theorem excluded_mutation : admitted r#"Date = Object;assert.sameValue( Date.prototype instanceof Date,false );
assert.sameValue(Date.prototype.__proto__,Object.prototype );"# = false := by kernel_rfl

#print axioms JsProof.Test262.DatePrototypeRoot.Boundary.excluded_substitute
#print axioms JsProof.Test262.DatePrototypeRoot.Boundary.excluded_lookup
#print axioms JsProof.Test262.DatePrototypeRoot.Boundary.excluded_mutation

end JsProof.Test262.DatePrototypeRoot.Boundary
