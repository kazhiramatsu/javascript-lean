import Test262SpeciesIdentity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SpeciesIdentity.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := SpeciesIdentity.lexAll s | none
  let c ← SpeciesIdentity.parse ts
  return SpeciesIdentity.check c

theorem inherited : checked r#"class CustomList extends Array {}; assert.sameValue(CustomList[Symbol.species],CustomList);"# = some true := by kernel_rfl
theorem multiple : checked r#"assert.sameValue(Object.getOwnPropertyDescriptor(RegExp.prototype,"unicodeSets").get.name,"get unicodeSets");assert.sameValue(Object.getOwnPropertyDescriptor(RegExp.prototype,"dotAll").get.name,"get dotAll");"# = some true := by kernel_rfl
theorem twice : checked r#"function inspectGetter(holder, name) { var reference = Object.getOwnPropertyDescriptor(holder, Symbol.species).get; return reference && reference.name; }assert.sameValue(inspectGetter(Set,Symbol.species),"get [Symbol.species]");assert.sameValue(inspectGetter(Promise,Symbol.species),"get [Symbol.species]");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.SpeciesIdentity.Ordinary.inherited
#print axioms JsProof.Test262.SpeciesIdentity.Ordinary.multiple
#print axioms JsProof.Test262.SpeciesIdentity.Ordinary.twice

end JsProof.Test262.SpeciesIdentity.Ordinary
