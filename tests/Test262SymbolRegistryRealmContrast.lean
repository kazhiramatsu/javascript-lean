import Test262SymbolRegistryRealm
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SymbolRegistryRealm.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem contrast_keys : checked r#"var Foreign = $262.createRealm().global.Symbol; assert.notSameValue(Foreign.for("x"),Symbol.for("x"));"# = some false := by kernel_rfl

theorem contrast_wrong : checked r#"var Foreign = $262.createRealm().global.Symbol; assert.sameValue(Foreign.keyFor(Symbol.for("k")), "K");"# = some false := by kernel_rfl

theorem contrast_identity : checked r#"var Foreign = $262.createRealm().global.Symbol; assert.sameValue(Foreign.for, Symbol.for);"# = some false := by kernel_rfl

theorem contrast_type : checked r#"var Foreign = $262.createRealm().global.Symbol; assert.throws(TypeError, function() { Foreign.keyFor(0); });"# = some false := by kernel_rfl

theorem contrast_to_string : checked r#"var Foreign = $262.createRealm().global.Symbol; assert.throws(TypeError, function() { Foreign.for(Symbol()); });"# = some false := by kernel_rfl

end JsProof.Test262.SymbolRegistryRealm.Controls

#print axioms JsProof.Test262.SymbolRegistryRealm.Controls.contrast_keys
#print axioms JsProof.Test262.SymbolRegistryRealm.Controls.contrast_wrong
#print axioms JsProof.Test262.SymbolRegistryRealm.Controls.contrast_identity
#print axioms JsProof.Test262.SymbolRegistryRealm.Controls.contrast_type
#print axioms JsProof.Test262.SymbolRegistryRealm.Controls.contrast_to_string
