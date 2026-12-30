import Test262RegExpInventory
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpInventory.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpInventory.lexAll s | none
  let c ← RegExpInventory.parse ts
  return RegExpInventory.check c

theorem slots : checked r#"var keys=["dotAll","flags","hasIndices",];for(var code of keys){var holder=Object.getOwnPropertyDescriptor(RegExp.prototype,code);assert.sameValue("get" in holder,true);assert.sameValue(holder.enumerable,false);}"# = some true := by kernel_rfl
theorem pair : checked r#"var keys=["source","unicodeSets"];for(var code of keys){var holder=Object.getOwnPropertyDescriptor(RegExp.prototype,code);assert.sameValue(holder.configurable,true);assert.sameValue("writable" in holder,false);assert.sameValue("set" in holder,true);}"# = some true := by kernel_rfl
theorem duplicate : checked r#"var keys=["sticky","sticky",];for(var code of keys){var holder=Object.getOwnPropertyDescriptor(RegExp.prototype,code);assert.sameValue("get" in holder,true);assert.sameValue(holder.enumerable,false);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpInventory.Ordinary.slots
#print axioms JsProof.Test262.RegExpInventory.Ordinary.pair
#print axioms JsProof.Test262.RegExpInventory.Ordinary.duplicate

end JsProof.Test262.RegExpInventory.Ordinary
