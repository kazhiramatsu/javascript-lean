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

theorem brand_direct : checked r#"const s = Symbol("s"); assert.sameValue(s.valueOf(), s);"# = some true := by kernel_rfl

theorem brand_boxed : checked r#"const s = Symbol("s"); assert.sameValue(Symbol.prototype.valueOf.call(Object(s)), s);"# = some true := by kernel_rfl

theorem brand_prototype : checked r#"assert.throws(TypeError, function() { Symbol.prototype.valueOf(); });"# = some true := by kernel_rfl

theorem brand_proxy : checked r#"const getter = Object.getOwnPropertyDescriptor(Symbol.prototype,"description").get; assert.throws(TypeError, function() { getter.call(new Proxy({},{})); });"# = some true := by kernel_rfl

theorem brand_no_convert : checked r#"var valueOf = Symbol.prototype.valueOf; assert.throws(TypeError, function() { valueOf.call({toString:function() { throw new Test262Error(); }}); });"# = some true := by kernel_rfl

theorem brand_wrong : checked r#"assert.throws(TypeError, function() { Symbol.prototype.valueOf.call(Symbol()); });"# = some false := by kernel_rfl

theorem brand_equal_description : checked r#"assert.sameValue(Symbol("k").valueOf(), Symbol("k"));"# = some false := by kernel_rfl

theorem brand_wrong_wrapper : checked r#"const s = Symbol("x"); assert.sameValue(Object(s).valueOf(), Object(s));"# = some false := by kernel_rfl

end JsProof.Test262.SymbolMethod.Controls

#print axioms JsProof.Test262.SymbolMethod.Controls.brand_direct
#print axioms JsProof.Test262.SymbolMethod.Controls.brand_boxed
#print axioms JsProof.Test262.SymbolMethod.Controls.brand_prototype
#print axioms JsProof.Test262.SymbolMethod.Controls.brand_proxy
#print axioms JsProof.Test262.SymbolMethod.Controls.brand_no_convert
#print axioms JsProof.Test262.SymbolMethod.Controls.brand_wrong
#print axioms JsProof.Test262.SymbolMethod.Controls.brand_equal_description
#print axioms JsProof.Test262.SymbolMethod.Controls.brand_wrong_wrapper
