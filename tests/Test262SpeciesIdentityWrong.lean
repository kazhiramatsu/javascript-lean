import Test262SpeciesIdentity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SpeciesIdentity.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := SpeciesIdentity.lexAll s | none
  let c ← SpeciesIdentity.parse ts
  return SpeciesIdentity.check c

theorem wrong_receiver : checked r#"class CustomList extends Array {}; assert.sameValue(CustomList[Symbol.species],Array);"# = some false := by kernel_rfl
theorem wrong_flag : checked r#"assert.sameValue(Object.getOwnPropertyDescriptor(RegExp.prototype,"unicodeSets").get.name,"get unicodeSets");assert.sameValue(Object.getOwnPropertyDescriptor(RegExp.prototype,"dotAll").get.name,"get dotall");"# = some false := by kernel_rfl
theorem wrong_receiver_name : checked r#"function inspectGetter(holder, name) { var reference = Object.getOwnPropertyDescriptor(holder, Symbol.species).get; return reference && reference.name; }assert.sameValue(inspectGetter(Set,Symbol.species),"get species");assert.sameValue(inspectGetter(Promise,Symbol.species),"get [Symbol.species]");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.SpeciesIdentity.Wrong.wrong_receiver
#print axioms JsProof.Test262.SpeciesIdentity.Wrong.wrong_flag
#print axioms JsProof.Test262.SpeciesIdentity.Wrong.wrong_receiver_name

end JsProof.Test262.SpeciesIdentity.Wrong
