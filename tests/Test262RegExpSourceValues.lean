import Test262RegExpSource
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSource.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem values_symbol : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"source").get;var ident=Symbol();assert.throws(TypeError,function(){get.call(ident);});"# = some true := by kernel_rfl

theorem values_text : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"source").get;assert.throws(TypeError,function(){get.call("[a-z]");});"# = some true := by kernel_rfl

theorem values_members : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"source").get;assert.throws(TypeError,function(){get.call(false);});assert.throws(TypeError,function(){get.call(2);});"# = some true := by kernel_rfl

theorem values_null : checked r#"var get=Object.getOwnPropertyDescriptor(RegExp.prototype,"source").get;assert.throws(TypeError,function(){get.call(undefined);});assert.throws(TypeError,function(){get.call(null);});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSource.Controls

#print axioms JsProof.Test262.RegExpSource.Controls.values_symbol
#print axioms JsProof.Test262.RegExpSource.Controls.values_text
#print axioms JsProof.Test262.RegExpSource.Controls.values_members
#print axioms JsProof.Test262.RegExpSource.Controls.values_null
