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

theorem shared_key : checked r#"var Foreign = $262.createRealm().global.Symbol; assert.sameValue(Foreign.for("x"),Symbol.for("x"));"# = some true := by kernel_rfl

theorem shared_lookup : checked r#"var Foreign = $262.createRealm().global.Symbol; assert.sameValue(Symbol.keyFor(Foreign.for("k")), "k");"# = some true := by kernel_rfl

theorem shared_reverse : checked r#"var Foreign = $262.createRealm().global.Symbol; assert.sameValue(Foreign.keyFor(Symbol.for("k")), "k");"# = some true := by kernel_rfl

theorem shared_fresh : checked r#"var Foreign = $262.createRealm().global.Symbol; assert.notSameValue(Foreign("k"),Symbol("k"));"# = some true := by kernel_rfl

theorem shared_hook_error : checked r#"var Foreign = $262.createRealm().global.Symbol; assert.throws(Test262Error, function() { Foreign.for({toString:function() { throw new Test262Error(); }}); });"# = some true := by kernel_rfl

end JsProof.Test262.SymbolRegistryRealm.Controls

#print axioms JsProof.Test262.SymbolRegistryRealm.Controls.shared_key
#print axioms JsProof.Test262.SymbolRegistryRealm.Controls.shared_lookup
#print axioms JsProof.Test262.SymbolRegistryRealm.Controls.shared_reverse
#print axioms JsProof.Test262.SymbolRegistryRealm.Controls.shared_fresh
#print axioms JsProof.Test262.SymbolRegistryRealm.Controls.shared_hook_error
