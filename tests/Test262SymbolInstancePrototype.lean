import Test262SymbolInstance
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SymbolInstance.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem prototype_plain : checked r#"assert.sameValue(Object.getPrototypeOf(Symbol()).constructor,Symbol);"# = some true := by kernel_rfl

theorem prototype_boxed : checked r#"assert.sameValue(Object.getPrototypeOf(Object(Symbol('n'))).constructor,Symbol);"# = some true := by kernel_rfl

theorem prototype_object : checked r#"assert.sameValue(Object.getPrototypeOf(Symbol('n')).constructor,Object);"# = some false := by kernel_rfl

theorem prototype_wrong : checked r#"assert.sameValue(Object.getPrototypeOf(Object(Symbol())).constructor,BigInt);"# = some false := by kernel_rfl

end JsProof.Test262.SymbolInstance.Controls

#print axioms JsProof.Test262.SymbolInstance.Controls.prototype_plain
#print axioms JsProof.Test262.SymbolInstance.Controls.prototype_boxed
#print axioms JsProof.Test262.SymbolInstance.Controls.prototype_object
#print axioms JsProof.Test262.SymbolInstance.Controls.prototype_wrong
