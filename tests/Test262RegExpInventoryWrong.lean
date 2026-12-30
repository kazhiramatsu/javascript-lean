import Test262RegExpInventory
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpInventory.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpInventory.lexAll s | none
  let c ← RegExpInventory.parse ts
  return RegExpInventory.check c

theorem stored : checked r#"var keys=["global"];for(var code of keys){var holder=Object.getOwnPropertyDescriptor(RegExp.prototype,code);assert.sameValue("value" in holder,true);}"# = some false := by kernel_rfl
theorem changed : checked r#"var keys=["flags"];for(var code of keys){var holder=Object.getOwnPropertyDescriptor(RegExp.prototype,code);assert.sameValue(holder.configurable,false);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpInventory.Wrong.stored
#print axioms JsProof.Test262.RegExpInventory.Wrong.changed

end JsProof.Test262.RegExpInventory.Wrong
