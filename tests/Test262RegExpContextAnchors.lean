import Test262RegExpContext
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpContext.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem anchors_multi : checked r#"assert.sameValue(/^q/m.exec("a\u2028q").index,2);"# = some true := by kernel_rfl

theorem anchors_end : checked r#"assert.sameValue(/k$/m.exec("k\u2029z")[0],"k");"# = some true := by kernel_rfl

theorem anchors_word : checked r#"assert.sameValue(/\b_\b/.exec("b _ ").index,2);"# = some true := by kernel_rfl

theorem anchors_inside : checked r#"assert.sameValue(/\Ba\B/.exec("cac").index,1);"# = some true := by kernel_rfl

theorem anchors_sticky : checked r#"assert(!/\Bz/y.test("zz"));"# = some true := by kernel_rfl

theorem anchors_bmp : checked r#"assert(/\B/.test(""));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpContext.Controls

#print axioms JsProof.Test262.RegExpContext.Controls.anchors_multi
#print axioms JsProof.Test262.RegExpContext.Controls.anchors_end
#print axioms JsProof.Test262.RegExpContext.Controls.anchors_word
#print axioms JsProof.Test262.RegExpContext.Controls.anchors_inside
#print axioms JsProof.Test262.RegExpContext.Controls.anchors_sticky
#print axioms JsProof.Test262.RegExpContext.Controls.anchors_bmp
