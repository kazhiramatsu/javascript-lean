import Test262SymbolMethod
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SymbolMethod.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem string_direct : checked r#"assert.sameValue(String(Symbol("a")), "Symbol(a)");"# = some true := by kernel_rfl

theorem string_empty : checked r#"assert.sameValue(Symbol().toString(), Symbol("").toString());"# = some true := by kernel_rfl

theorem string_wrapped : checked r#"assert.sameValue(Object(Symbol("a")).toString(), "Symbol(a)");"# = some true := by kernel_rfl

theorem string_coercion : checked r#"assert.throws(TypeError, function() { String(Object(Symbol("x"))); });"# = some true := by kernel_rfl

theorem string_prototype : checked r#"assert.sameValue(Object.getPrototypeOf(Symbol("a")), Symbol.prototype);"# = some true := by kernel_rfl

theorem string_hidden : checked r#"assert.sameValue(Symbol().toString(), "Symbol(undefined)");"# = some false := by kernel_rfl

theorem string_tag : checked r#"assert.sameValue(Symbol.toPrimitive.toString(), "Symbol(toPrimitive)");"# = some false := by kernel_rfl

theorem string_parent : checked r#"assert.notSameValue(Object.getPrototypeOf(Symbol("a")), Symbol.prototype);"# = some false := by kernel_rfl

end JsProof.Test262.SymbolMethod.Controls

#print axioms JsProof.Test262.SymbolMethod.Controls.string_direct
#print axioms JsProof.Test262.SymbolMethod.Controls.string_empty
#print axioms JsProof.Test262.SymbolMethod.Controls.string_wrapped
#print axioms JsProof.Test262.SymbolMethod.Controls.string_coercion
#print axioms JsProof.Test262.SymbolMethod.Controls.string_prototype
#print axioms JsProof.Test262.SymbolMethod.Controls.string_hidden
#print axioms JsProof.Test262.SymbolMethod.Controls.string_tag
#print axioms JsProof.Test262.SymbolMethod.Controls.string_parent
