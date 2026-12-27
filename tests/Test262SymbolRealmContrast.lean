import Test262SymbolRealm
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SymbolRealm.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem contrast_constructor : checked r#"var other=$262.createRealm().global.Symbol;assert.notSameValue(Symbol,other);"# = some true := by kernel_rfl

theorem contrast_methods : checked r#"var other=$262.createRealm().global.Symbol;assert.notSameValue(Symbol.for,other.for);assert.notSameValue(Symbol.keyFor,other.keyFor);"# = some true := by kernel_rfl

theorem contrast_mistaken_constructor : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol,other);"# = some false := by kernel_rfl

theorem contrast_mistaken_identity : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.iterator,other.asyncIterator);"# = some false := by kernel_rfl

theorem contrast_mistaken_split : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.toPrimitive,other.split);"# = some false := by kernel_rfl

theorem contrast_mistaken_distinct : checked r#"var other=$262.createRealm().global.Symbol;assert.notSameValue(Symbol.toPrimitive,other.toPrimitive);"# = some false := by kernel_rfl

theorem contrast_mistaken_method : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.keyFor,other.keyFor);"# = some false := by kernel_rfl

theorem contrast_last_fails : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.toStringTag,other.toStringTag);assert.sameValue(Symbol.match,other.matchAll);"# = some false := by kernel_rfl

end JsProof.Test262.SymbolRealm.Controls

#print axioms JsProof.Test262.SymbolRealm.Controls.contrast_constructor
#print axioms JsProof.Test262.SymbolRealm.Controls.contrast_methods
#print axioms JsProof.Test262.SymbolRealm.Controls.contrast_mistaken_constructor
#print axioms JsProof.Test262.SymbolRealm.Controls.contrast_mistaken_identity
#print axioms JsProof.Test262.SymbolRealm.Controls.contrast_mistaken_split
#print axioms JsProof.Test262.SymbolRealm.Controls.contrast_mistaken_distinct
#print axioms JsProof.Test262.SymbolRealm.Controls.contrast_mistaken_method
#print axioms JsProof.Test262.SymbolRealm.Controls.contrast_last_fails
