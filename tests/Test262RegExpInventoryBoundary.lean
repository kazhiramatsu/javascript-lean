import Test262RegExpInventory
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpInventory.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpInventory.lexAll s | return false
  return (RegExpInventory.parse ts).isSome

theorem excluded_wrong_object : admitted r#"var keys=["dotAll","flags","hasIndices",];for(var code of keys){var holder=Object.getOwnPropertyDescriptor(RegExp,code);assert.sameValue("get" in holder,true);assert.sameValue(holder.enumerable,false);}"# = false := by kernel_rfl
theorem excluded_wrong_class : admitted r#"var keys=["exec"];for(var code of keys){var holder=Object.getOwnPropertyDescriptor(RegExp.prototype,code);assert.sameValue("get" in holder,true);assert.sameValue(holder.enumerable,false);}"# = false := by kernel_rfl
theorem excluded_wrong_key : admitted r#"var keys=["dotAll","flags","hasIndices",];for(var code of keys){var holder=Object.getOwnPropertyDescriptor(RegExp.prototype,other);assert.sameValue("get" in holder,true);assert.sameValue(holder.enumerable,false);}"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var keys=["dotAll","flags","hasIndices",];for(var code of keys){var code=Object.getOwnPropertyDescriptor(RegExp.prototype,code);assert.sameValue("get" in holder,true);assert.sameValue(holder.enumerable,false);}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Object=["dotAll","flags","hasIndices",];for(var code of Object){var holder=Object.getOwnPropertyDescriptor(RegExp.prototype,code);assert.sameValue("get" in holder,true);assert.sameValue(holder.enumerable,false);}"# = false := by kernel_rfl
theorem excluded_wrong_record : admitted r#"var keys=["dotAll","flags","hasIndices",];for(var code of keys){var holder=Object.getOwnPropertyDescriptor(RegExp.prototype,code);assert.sameValue("get" in holder,true);assert.sameValue(keys.enumerable,false);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpInventory.Boundary.excluded_wrong_object
#print axioms JsProof.Test262.RegExpInventory.Boundary.excluded_wrong_class
#print axioms JsProof.Test262.RegExpInventory.Boundary.excluded_wrong_key
#print axioms JsProof.Test262.RegExpInventory.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpInventory.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpInventory.Boundary.excluded_wrong_record

end JsProof.Test262.RegExpInventory.Boundary
