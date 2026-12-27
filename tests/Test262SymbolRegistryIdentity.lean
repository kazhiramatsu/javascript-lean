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

theorem identity_canonical : checked r#"const key = "entry"; assert.sameValue(Symbol.for(key), Symbol.for("entry"));"# = some true := by kernel_rfl

theorem identity_fresh : checked r#"assert.notSameValue(Symbol("s"), Symbol("s"));"# = some true := by kernel_rfl

theorem identity_alias : checked r#"var a = Symbol(); var b = a; a = Symbol(); assert.notSameValue(a, b);"# = some true := by kernel_rfl

theorem identity_named : checked r#"assert.notSameValue(Symbol.iterator, Symbol.for("Symbol.iterator"));"# = some true := by kernel_rfl

theorem identity_nameless : checked r#"assert.notSameValue(Symbol(), Symbol(undefined));"# = some true := by kernel_rfl

theorem identity_type : checked r#"assert.sameValue(typeof Symbol.keyFor, "function");"# = some true := by kernel_rfl

theorem identity_wrong : checked r#"assert.sameValue(Symbol("s"), Symbol("s"));"# = some false := by kernel_rfl

theorem identity_failed_alias : checked r#"const s = Symbol("x"); assert.notSameValue(s,s);"# = some false := by kernel_rfl

theorem identity_mixed : checked r#"assert.sameValue(Symbol.for("k"), Symbol("k"));"# = some false := by kernel_rfl

end JsProof.Test262.SymbolRegistry.Controls

#print axioms JsProof.Test262.SymbolRegistry.Controls.identity_canonical
#print axioms JsProof.Test262.SymbolRegistry.Controls.identity_fresh
#print axioms JsProof.Test262.SymbolRegistry.Controls.identity_alias
#print axioms JsProof.Test262.SymbolRegistry.Controls.identity_named
#print axioms JsProof.Test262.SymbolRegistry.Controls.identity_nameless
#print axioms JsProof.Test262.SymbolRegistry.Controls.identity_type
#print axioms JsProof.Test262.SymbolRegistry.Controls.identity_wrong
#print axioms JsProof.Test262.SymbolRegistry.Controls.identity_failed_alias
#print axioms JsProof.Test262.SymbolRegistry.Controls.identity_mixed
