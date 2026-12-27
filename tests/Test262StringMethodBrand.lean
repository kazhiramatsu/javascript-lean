import Test262StringMethod
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringMethod.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem brand_null : checked r#"var m=String.prototype.valueOf;assert.throws(TypeError,function(){m.call(null);});"# = some true := by kernel_rfl

theorem brand_missing : checked r#"var m=String.prototype.valueOf;assert.throws(TypeError,function(){m.call();});"# = some true := by kernel_rfl

theorem brand_fake : checked r#"var m=String.prototype.toString;assert.throws(TypeError,function(){m.call({toString:function(){return 'x';}});});"# = some true := by kernel_rfl

theorem brand_array : checked r#"var m=String.prototype.valueOf;assert.throws(TypeError,function(){m.call(['a','b']);});"# = some true := by kernel_rfl

theorem brand_symbol : checked r#"var m=String.prototype.toString;assert.throws(TypeError,function(){m.call(Symbol('a'));});"# = some true := by kernel_rfl

theorem brand_loan : checked r#"var m=String.prototype.valueOf;assert.throws(TypeError,function(){''+{valueOf:m};});"# = some true := by kernel_rfl

theorem brand_wrong : checked r#"var m=String.prototype.toString;assert.throws(TypeError,function(){m.call(new String(''));});"# = some false := by kernel_rfl

theorem brand_converted : checked r#"var m=String.prototype.valueOf;assert.throws(TypeError,function(){'a'.concat(Object('b'));});"# = some false := by kernel_rfl

end JsProof.Test262.StringMethod.Controls

#print axioms JsProof.Test262.StringMethod.Controls.brand_null
#print axioms JsProof.Test262.StringMethod.Controls.brand_missing
#print axioms JsProof.Test262.StringMethod.Controls.brand_fake
#print axioms JsProof.Test262.StringMethod.Controls.brand_array
#print axioms JsProof.Test262.StringMethod.Controls.brand_symbol
#print axioms JsProof.Test262.StringMethod.Controls.brand_loan
#print axioms JsProof.Test262.StringMethod.Controls.brand_wrong
#print axioms JsProof.Test262.StringMethod.Controls.brand_converted
