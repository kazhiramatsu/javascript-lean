import Test262SpeciesIdentity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SpeciesIdentity.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SpeciesIdentity.lexAll s | return false
  return (SpeciesIdentity.parse ts).isSome

theorem excluded_rebound : admitted r#"class RegExp extends Array {}; assert.sameValue(RegExp[Symbol.species],RegExp);"# = false := by kernel_rfl
theorem excluded_own : admitted r#"class CustomList extends Array { static get [Symbol.species](){ return Array; }}; assert.sameValue(CustomList[Symbol.species],CustomList);"# = false := by kernel_rfl
theorem excluded_function_body : admitted r#"function inspectGetter(holder, name) { var reference = Object.getOwnPropertyDescriptor(holder, Symbol.species).get; return
 reference && reference.name; }assert.sameValue(inspectGetter(Set,Symbol.species),"get [Symbol.species]");assert.sameValue(inspectGetter(Promise,Symbol.species),"get [Symbol.species]");"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"function inspectGetter(holder, holder) { var reference = Object.getOwnPropertyDescriptor(holder, Symbol.species).get; return reference && reference.name; }assert.sameValue(inspectGetter(Set,Symbol.species),"get [Symbol.species]");assert.sameValue(inspectGetter(Promise,Symbol.species),"get [Symbol.species]");"# = false := by kernel_rfl
theorem excluded_unused : admitted r#"function inspectGetter(holder, name) { var reference = Object.getOwnPropertyDescriptor(name, Symbol.species).get; return reference && reference.name; }assert.sameValue(inspectGetter(Set,Symbol.species),"get [Symbol.species]");assert.sameValue(inspectGetter(Promise,Symbol.species),"get [Symbol.species]");"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"assert.sameValue(Object.getOwnPropertyDescriptor(RegExp.prototype,"unicodeSets").get.name,"get unicodeSets");assert.sameValue(Object.getOwnPropertyDescriptor(RegExp.prototype,"dot"+"All").get.name,"get dotAll");"# = false := by kernel_rfl
theorem excluded_outside : admitted r#"assert.sameValue(Object.getOwnPropertyDescriptor(RegExp.prototype,"unicodeSets").get.name,"get unicodeSets");assert.sameValue(Object.getOwnPropertyDescriptor(RegExp.prototype,"dotAll").get.name,"get dotAll");unexpected();"# = false := by kernel_rfl

#print axioms JsProof.Test262.SpeciesIdentity.Boundary.excluded_rebound
#print axioms JsProof.Test262.SpeciesIdentity.Boundary.excluded_own
#print axioms JsProof.Test262.SpeciesIdentity.Boundary.excluded_function_body
#print axioms JsProof.Test262.SpeciesIdentity.Boundary.excluded_duplicate
#print axioms JsProof.Test262.SpeciesIdentity.Boundary.excluded_unused
#print axioms JsProof.Test262.SpeciesIdentity.Boundary.excluded_computed
#print axioms JsProof.Test262.SpeciesIdentity.Boundary.excluded_outside

end JsProof.Test262.SpeciesIdentity.Boundary
