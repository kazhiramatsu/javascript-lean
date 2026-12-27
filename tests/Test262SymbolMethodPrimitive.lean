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

theorem primitive_hint : checked r#"const s = Symbol.for("x"); assert.sameValue(s[Symbol.toPrimitive]("number"), s);"# = some true := by kernel_rfl

theorem primitive_symbol : checked r#"assert.sameValue(Object(Symbol.toPrimitive)[Symbol.toPrimitive](), Symbol.toPrimitive);"# = some true := by kernel_rfl

theorem primitive_other_hint : checked r#"const s = Symbol("x"); assert.sameValue(Symbol.prototype[Symbol.toPrimitive].call(Object(s), 7), s);"# = some true := by kernel_rfl

theorem primitive_invalid : checked r#"assert.throws(TypeError,function(){ Symbol.prototype[Symbol.toPrimitive].call(undefined); });"# = some true := by kernel_rfl

theorem primitive_type : checked r#"assert.sameValue(typeof Symbol.prototype[Symbol.toPrimitive], "function");"# = some true := by kernel_rfl

theorem primitive_new : checked r#"const s = Symbol("x"); assert.notSameValue(Object(s)[Symbol.toPrimitive](), s);"# = some false := by kernel_rfl

theorem primitive_return : checked r#"assert.sameValue(Symbol.iterator[Symbol.toPrimitive](), "Symbol.iterator");"# = some false := by kernel_rfl

theorem primitive_wrong : checked r#"assert.throws(TypeError,function(){ Symbol.prototype[Symbol.toPrimitive].call(Symbol.iterator); });"# = some false := by kernel_rfl

end JsProof.Test262.SymbolMethod.Controls

#print axioms JsProof.Test262.SymbolMethod.Controls.primitive_hint
#print axioms JsProof.Test262.SymbolMethod.Controls.primitive_symbol
#print axioms JsProof.Test262.SymbolMethod.Controls.primitive_other_hint
#print axioms JsProof.Test262.SymbolMethod.Controls.primitive_invalid
#print axioms JsProof.Test262.SymbolMethod.Controls.primitive_type
#print axioms JsProof.Test262.SymbolMethod.Controls.primitive_new
#print axioms JsProof.Test262.SymbolMethod.Controls.primitive_return
#print axioms JsProof.Test262.SymbolMethod.Controls.primitive_wrong
