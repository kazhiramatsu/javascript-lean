import Test262SymbolRegistry
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SymbolRegistry.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem reverse_empty : checked r#"assert.sameValue(Symbol.keyFor(Symbol.for("")), "");"# = some true := by kernel_rfl

theorem reverse_undefined : checked r#"assert.sameValue(Symbol.keyFor(Symbol.for()), "undefined");"# = some true := by kernel_rfl

theorem reverse_private : checked r#"assert.sameValue(Symbol.keyFor(Symbol("k")), undefined);"# = some true := by kernel_rfl

theorem reverse_constant : checked r#"assert.sameValue(Symbol.keyFor(Symbol.toPrimitive), undefined);"# = some true := by kernel_rfl

theorem reverse_wrapper : checked r#"assert.throws(TypeError, function() { Symbol.keyFor(Object(Symbol.for("x"))); });"# = some true := by kernel_rfl

theorem reverse_brand : checked r#"assert.throws(TypeError, function() { Symbol.keyFor({toString:function() { throw new Test262Error(); }}); });"# = some true := by kernel_rfl

theorem reverse_invented : checked r#"assert.sameValue(Symbol.keyFor(Symbol("k")), "k");"# = some false := by kernel_rfl

theorem reverse_unwrapped : checked r#"assert.throws(Test262Error, function() { Symbol.keyFor(Object(Symbol())); });"# = some false := by kernel_rfl

theorem reverse_coercion : checked r#"assert.throws(Test262Error, function() { Symbol.keyFor({toString:function() { throw new Test262Error(); }}); });"# = some false := by kernel_rfl

end JsProof.Test262.SymbolRegistry.Controls

#print axioms JsProof.Test262.SymbolRegistry.Controls.reverse_empty
#print axioms JsProof.Test262.SymbolRegistry.Controls.reverse_undefined
#print axioms JsProof.Test262.SymbolRegistry.Controls.reverse_private
#print axioms JsProof.Test262.SymbolRegistry.Controls.reverse_constant
#print axioms JsProof.Test262.SymbolRegistry.Controls.reverse_wrapper
#print axioms JsProof.Test262.SymbolRegistry.Controls.reverse_brand
#print axioms JsProof.Test262.SymbolRegistry.Controls.reverse_invented
#print axioms JsProof.Test262.SymbolRegistry.Controls.reverse_unwrapped
#print axioms JsProof.Test262.SymbolRegistry.Controls.reverse_coercion
