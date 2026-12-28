import Test262RegExpAttributes
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpAttributes.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem return_symbol : checked r#"var m=/x/;var v;m.exec=function(){return v;};assert.sameValue(typeof m[Symbol.match],'function');v=Symbol.match;assert.throws(TypeError,function(){m[Symbol.match]('ax');});v=false;assert.throws(TypeError,function(){m[Symbol.match]('ax');});"# = some true := by kernel_rfl

theorem return_identity : checked r#"var m=/x/;var v;m.exec=function(){return v;};v={};assert.sameValue(m[Symbol.match]('ax'),v);v=null;assert.sameValue(m[Symbol.match]('ax'),v);"# = some true := by kernel_rfl

theorem return_current : checked r#"var v;var m=/x/;m.exec=function(){v={};return v;};assert.sameValue(m[Symbol.match]('ax'),v);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpAttributes.Controls

#print axioms JsProof.Test262.RegExpAttributes.Controls.return_symbol
#print axioms JsProof.Test262.RegExpAttributes.Controls.return_identity
#print axioms JsProof.Test262.RegExpAttributes.Controls.return_current
