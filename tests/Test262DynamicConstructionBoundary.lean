import Test262DynamicConstruction
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DynamicConstruction.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DynamicConstruction.lexAll s | return false
  return (DynamicConstruction.parse ts).isSome

theorem excluded_alias : admitted r#"var Maker=Function("item","var copy=item;this.slot=copy+1;return false;");var made=new Other(6);assert.sameValue(typeof made,"object");assert.sameValue(made.constructor,Maker);assert.sameValue(made.slot,7);"# = false := by kernel_rfl
theorem excluded_target : admitted r#"var Maker=Function("item","var copy=item;this.slot=copy+1;return false;");var made=new Maker(6);assert.sameValue(typeof made,"object");assert.sameValue(made.constructor,Other);assert.sameValue(made.slot,7);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Maker=Function("item","var copy=item;this.slot=copy+1;return false;");var Maker=new Maker(6);assert.sameValue(typeof Maker,"object");assert.sameValue(Maker.constructor,Maker);assert.sameValue(Maker.slot,7);"# = false := by kernel_rfl
theorem excluded_precedence : admitted r#"assert.sameValue(new Function("first,last","var saved=first;this.finalValue=last;return saved+last;")("label",3),"label3");assert.sameValue(typeof saved,"undefined");assert.sameValue(finalValue,3);"# = false := by kernel_rfl
theorem excluded_unexpected : admitted r#"var Build=new Function("var local=3;this.answer=local+4;return 0;");var box=new Build;assert.sameValue(box.answer,7);box.answer=7;"# = false := by kernel_rfl
theorem excluded_no_claim : admitted r#"var Build=new Function("var local=3;this.answer=local+4;return 0;");var box=new Build;"# = false := by kernel_rfl

#print axioms JsProof.Test262.DynamicConstruction.Boundary.excluded_alias
#print axioms JsProof.Test262.DynamicConstruction.Boundary.excluded_target
#print axioms JsProof.Test262.DynamicConstruction.Boundary.excluded_shadow
#print axioms JsProof.Test262.DynamicConstruction.Boundary.excluded_precedence
#print axioms JsProof.Test262.DynamicConstruction.Boundary.excluded_unexpected
#print axioms JsProof.Test262.DynamicConstruction.Boundary.excluded_no_claim

end JsProof.Test262.DynamicConstruction.Boundary
