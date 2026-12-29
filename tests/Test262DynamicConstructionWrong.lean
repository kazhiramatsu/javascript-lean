import Test262DynamicConstruction
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DynamicConstruction.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DynamicConstruction.lexAll s | none
  let c ← DynamicConstruction.parse ts
  return DynamicConstruction.check c

theorem no_leak : checked r#"assert.sameValue((new Function("first,last","var saved=first;this.finalValue=last;return saved+last;"))("label",3),"label3");assert.sameValue(typeof saved,"string");assert.sameValue(finalValue,3);"# = some false := by kernel_rfl
theorem wrong_slot : checked r#"var Maker=Function("item","var copy=item;this.slot=copy+1;return false;");var made=new Maker(6);assert.sameValue(typeof made,"object");assert.sameValue(made.constructor,Maker);assert.sameValue(made.slot,6);"# = some false := by kernel_rfl
theorem wrong_type : checked r#"var Maker=Function("item","var copy=item;this.slot=copy+1;return false;");var made=new Maker(6);assert.sameValue(typeof made,"boolean");assert.sameValue(made.constructor,Maker);assert.sameValue(made.slot,7);"# = some false := by kernel_rfl
theorem wrong_arithmetic : checked r#"assert.sameValue((new Function("first,last","var saved=first;this.finalValue=last;return saved+last;"))("label",3),"3label");assert.sameValue(typeof saved,"undefined");assert.sameValue(finalValue,3);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DynamicConstruction.Wrong.no_leak
#print axioms JsProof.Test262.DynamicConstruction.Wrong.wrong_slot
#print axioms JsProof.Test262.DynamicConstruction.Wrong.wrong_type
#print axioms JsProof.Test262.DynamicConstruction.Wrong.wrong_arithmetic

end JsProof.Test262.DynamicConstruction.Wrong
