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

theorem conversion_ordinary : checked r#"assert.sameValue(Symbol.for({toString:function() { return "k"; }}), Symbol.for("k"));"# = some true := by kernel_rfl

theorem conversion_throw : checked r#"assert.throws(Test262Error, function() { Symbol.for({toString:function() { throw new Test262Error(); }}); });"# = some true := by kernel_rfl

theorem conversion_symbol : checked r#"assert.throws(TypeError, function() { Symbol.for(Symbol()); });"# = some true := by kernel_rfl

theorem conversion_wrapper : checked r#"assert.throws(TypeError, function() { Symbol(Object(Symbol("s"))); });"# = some true := by kernel_rfl

theorem conversion_null : checked r#"assert.sameValue(Symbol(null).description, "null");"# = some true := by kernel_rfl

theorem conversion_undefined : checked r#"assert.sameValue(Symbol(undefined).description, undefined);"# = some true := by kernel_rfl

theorem conversion_number : checked r#"assert.sameValue(Symbol.for(-0), Symbol.for("0"));"# = some true := by kernel_rfl

theorem conversion_wrong : checked r#"assert.throws(TypeError, function() { Symbol.for({toString:function() { throw new Test262Error(); }}); });"# = some false := by kernel_rfl

theorem conversion_wrong_text : checked r#"assert.sameValue(Symbol().description, "undefined");"# = some false := by kernel_rfl

theorem conversion_wrong_null : checked r#"assert.sameValue(Symbol.for(null), Symbol.for(""));"# = some false := by kernel_rfl

end JsProof.Test262.SymbolRegistry.Controls

#print axioms JsProof.Test262.SymbolRegistry.Controls.conversion_ordinary
#print axioms JsProof.Test262.SymbolRegistry.Controls.conversion_throw
#print axioms JsProof.Test262.SymbolRegistry.Controls.conversion_symbol
#print axioms JsProof.Test262.SymbolRegistry.Controls.conversion_wrapper
#print axioms JsProof.Test262.SymbolRegistry.Controls.conversion_null
#print axioms JsProof.Test262.SymbolRegistry.Controls.conversion_undefined
#print axioms JsProof.Test262.SymbolRegistry.Controls.conversion_number
#print axioms JsProof.Test262.SymbolRegistry.Controls.conversion_wrong
#print axioms JsProof.Test262.SymbolRegistry.Controls.conversion_wrong_text
#print axioms JsProof.Test262.SymbolRegistry.Controls.conversion_wrong_null
