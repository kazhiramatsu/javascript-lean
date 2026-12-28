import Test262RegExpCompileGuard
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCompileGuard.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem brand_object : checked r#"var f=RegExp.prototype.compile; assert.sameValue(typeof f,"function"); assert.throws(TypeError,function(){f.call({});});"# = some true := by kernel_rfl

theorem brand_array : checked r#"var f=RegExp.prototype.compile; assert.throws(TypeError,function(){f.call([])});"# = some true := by kernel_rfl

theorem brand_symbol : checked r#"var fn=RegExp.prototype.compile; var k=Symbol(""); assert.throws(TypeError,function(){fn.call(k);}); assert.throws(TypeError,function(){fn.call(undefined);});"# = some true := by kernel_rfl

theorem brand_arguments : checked r#"var g=RegExp.prototype.compile; assert.throws(TypeError, function(){g.call(arguments);});"# = some true := by kernel_rfl

theorem brand_primitives : checked r#"var f=RegExp.prototype.compile; assert.throws(TypeError,function(){f.call(2);}); assert.throws(TypeError,function(){f.call("x");});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCompileGuard.Controls

#print axioms JsProof.Test262.RegExpCompileGuard.Controls.brand_object
#print axioms JsProof.Test262.RegExpCompileGuard.Controls.brand_array
#print axioms JsProof.Test262.RegExpCompileGuard.Controls.brand_symbol
#print axioms JsProof.Test262.RegExpCompileGuard.Controls.brand_arguments
#print axioms JsProof.Test262.RegExpCompileGuard.Controls.brand_primitives
