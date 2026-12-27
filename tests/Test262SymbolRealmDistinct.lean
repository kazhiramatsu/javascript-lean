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

theorem distinct_toStringTag : checked r#"var other=$262.createRealm().global.Symbol;assert.notSameValue(Symbol.toStringTag,other.asyncIterator);"# = some true := by kernel_rfl

theorem distinct_asyncIterator : checked r#"var other=$262.createRealm().global.Symbol;assert.notSameValue(Symbol.asyncIterator,other.hasInstance);"# = some true := by kernel_rfl

theorem distinct_hasInstance : checked r#"var other=$262.createRealm().global.Symbol;assert.notSameValue(Symbol.hasInstance,other.isConcatSpreadable);"# = some true := by kernel_rfl

theorem distinct_isConcatSpreadable : checked r#"var other=$262.createRealm().global.Symbol;assert.notSameValue(Symbol.isConcatSpreadable,other.iterator);"# = some true := by kernel_rfl

theorem distinct_iterator : checked r#"var other=$262.createRealm().global.Symbol;assert.notSameValue(Symbol.iterator,other.match);"# = some true := by kernel_rfl

theorem distinct_match : checked r#"var other=$262.createRealm().global.Symbol;assert.notSameValue(Symbol.match,other.matchAll);"# = some true := by kernel_rfl

theorem distinct_matchAll : checked r#"var other=$262.createRealm().global.Symbol;assert.notSameValue(Symbol.matchAll,other.replace);"# = some true := by kernel_rfl

theorem distinct_replace : checked r#"var other=$262.createRealm().global.Symbol;assert.notSameValue(Symbol.replace,other.search);"# = some true := by kernel_rfl

theorem distinct_search : checked r#"var other=$262.createRealm().global.Symbol;assert.notSameValue(Symbol.search,other.species);"# = some true := by kernel_rfl

theorem distinct_species : checked r#"var other=$262.createRealm().global.Symbol;assert.notSameValue(Symbol.species,other.split);"# = some true := by kernel_rfl

theorem distinct_split : checked r#"var other=$262.createRealm().global.Symbol;assert.notSameValue(Symbol.split,other.toPrimitive);"# = some true := by kernel_rfl

theorem distinct_toPrimitive : checked r#"var other=$262.createRealm().global.Symbol;assert.notSameValue(Symbol.toPrimitive,other.unscopables);"# = some true := by kernel_rfl

theorem distinct_unscopables : checked r#"var other=$262.createRealm().global.Symbol;assert.notSameValue(Symbol.unscopables,other.toStringTag);"# = some true := by kernel_rfl

end JsProof.Test262.SymbolRealm.Controls

#print axioms JsProof.Test262.SymbolRealm.Controls.distinct_toStringTag
#print axioms JsProof.Test262.SymbolRealm.Controls.distinct_asyncIterator
#print axioms JsProof.Test262.SymbolRealm.Controls.distinct_hasInstance
#print axioms JsProof.Test262.SymbolRealm.Controls.distinct_isConcatSpreadable
#print axioms JsProof.Test262.SymbolRealm.Controls.distinct_iterator
#print axioms JsProof.Test262.SymbolRealm.Controls.distinct_match
#print axioms JsProof.Test262.SymbolRealm.Controls.distinct_matchAll
#print axioms JsProof.Test262.SymbolRealm.Controls.distinct_replace
#print axioms JsProof.Test262.SymbolRealm.Controls.distinct_search
#print axioms JsProof.Test262.SymbolRealm.Controls.distinct_species
#print axioms JsProof.Test262.SymbolRealm.Controls.distinct_split
#print axioms JsProof.Test262.SymbolRealm.Controls.distinct_toPrimitive
#print axioms JsProof.Test262.SymbolRealm.Controls.distinct_unscopables
