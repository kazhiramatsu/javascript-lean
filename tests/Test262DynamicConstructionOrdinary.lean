import Test262DynamicConstruction
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DynamicConstruction.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DynamicConstruction.lexAll s | none
  let c ← DynamicConstruction.parse ts
  return DynamicConstruction.check c

theorem plus_string : checked r#"assert.sameValue((new Function("first,last","var saved=first;this.finalValue=last;return saved+last;"))("label",3),"label3");assert.sameValue(typeof saved,"undefined");assert.sameValue(finalValue,3);"# = some true := by kernel_rfl
theorem kept_instance : checked r#"var Maker=Function("item","var copy=item;this.slot=copy+1;return false;");var made=new Maker(6);assert.sameValue(typeof made,"object");assert.sameValue(made.constructor,Maker);assert.sameValue(made.slot,7);"# = some true := by kernel_rfl
theorem no_args : checked r#"var Build=new Function("var local=3;this.answer=local+4;return 0;");var box=new Build;assert.sameValue(box.answer,7);"# = some true := by kernel_rfl
theorem call_writes : checked r#"assert.sameValue(Function("var scratch=1;this.box=2;return scratch+3;")(),4);assert.sameValue(box,2);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DynamicConstruction.Ordinary.plus_string
#print axioms JsProof.Test262.DynamicConstruction.Ordinary.kept_instance
#print axioms JsProof.Test262.DynamicConstruction.Ordinary.no_args
#print axioms JsProof.Test262.DynamicConstruction.Ordinary.call_writes

end JsProof.Test262.DynamicConstruction.Ordinary
