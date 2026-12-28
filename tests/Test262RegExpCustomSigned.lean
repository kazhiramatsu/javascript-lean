import Test262RegExpCustom
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCustom.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem signed_initial : checked r#"var m=/x/;var seen;m.lastIndex=-0;m.exec=function(){seen=m.lastIndex;return null;};assert.sameValue(m[Symbol.search](''),-1);assert.sameValue(seen,0);assert.sameValue(m.lastIndex,-0);"# = some true := by kernel_rfl

theorem signed_restore : checked r#"var m=/x/;m.exec=function(){m.lastIndex=-0;return null;};assert.sameValue(m[Symbol.search](''),-1);assert.sameValue(m.lastIndex,0);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCustom.Controls

#print axioms JsProof.Test262.RegExpCustom.Controls.signed_initial
#print axioms JsProof.Test262.RegExpCustom.Controls.signed_restore
