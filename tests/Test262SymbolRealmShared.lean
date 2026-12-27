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

theorem shared_toStringTag : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.toStringTag,other.toStringTag);"# = some true := by kernel_rfl

theorem shared_asyncIterator : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.asyncIterator,other.asyncIterator);"# = some true := by kernel_rfl

theorem shared_hasInstance : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.hasInstance,other.hasInstance);"# = some true := by kernel_rfl

theorem shared_isConcatSpreadable : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.isConcatSpreadable,other.isConcatSpreadable);"# = some true := by kernel_rfl

theorem shared_iterator : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.iterator,other.iterator);"# = some true := by kernel_rfl

theorem shared_match : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.match,other.match);"# = some true := by kernel_rfl

theorem shared_matchAll : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.matchAll,other.matchAll);"# = some true := by kernel_rfl

theorem shared_replace : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.replace,other.replace);"# = some true := by kernel_rfl

theorem shared_search : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.search,other.search);"# = some true := by kernel_rfl

theorem shared_species : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.species,other.species);"# = some true := by kernel_rfl

theorem shared_split : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.split,other.split);"# = some true := by kernel_rfl

theorem shared_toPrimitive : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.toPrimitive,other.toPrimitive);"# = some true := by kernel_rfl

theorem shared_unscopables : checked r#"var other=$262.createRealm().global.Symbol;assert.sameValue(Symbol.unscopables,other.unscopables);"# = some true := by kernel_rfl

end JsProof.Test262.SymbolRealm.Controls

#print axioms JsProof.Test262.SymbolRealm.Controls.shared_toStringTag
#print axioms JsProof.Test262.SymbolRealm.Controls.shared_asyncIterator
#print axioms JsProof.Test262.SymbolRealm.Controls.shared_hasInstance
#print axioms JsProof.Test262.SymbolRealm.Controls.shared_isConcatSpreadable
#print axioms JsProof.Test262.SymbolRealm.Controls.shared_iterator
#print axioms JsProof.Test262.SymbolRealm.Controls.shared_match
#print axioms JsProof.Test262.SymbolRealm.Controls.shared_matchAll
#print axioms JsProof.Test262.SymbolRealm.Controls.shared_replace
#print axioms JsProof.Test262.SymbolRealm.Controls.shared_search
#print axioms JsProof.Test262.SymbolRealm.Controls.shared_species
#print axioms JsProof.Test262.SymbolRealm.Controls.shared_split
#print axioms JsProof.Test262.SymbolRealm.Controls.shared_toPrimitive
#print axioms JsProof.Test262.SymbolRealm.Controls.shared_unscopables
