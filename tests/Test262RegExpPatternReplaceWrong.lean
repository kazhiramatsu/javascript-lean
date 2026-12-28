import Test262RegExpPatternReplace
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpPatternReplace.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_order : checked r#"assert.sameValue("ik".replace(/(i)(k)/,"$2$1"),"ik");"# = some false := by kernel_rfl

theorem wrong_fold : checked r#"assert.sameValue("A".replace(/(a)/i,"$1"),"a");"# = some false := by kernel_rfl

theorem wrong_global : checked r#"assert.sameValue("xX".replace(/x/gi,"?"),"?X");"# = some false := by kernel_rfl

theorem wrong_many : checked r#"assert.sameValue("xx".replace(/x/,"?"),"??");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpPatternReplace.Controls

#print axioms JsProof.Test262.RegExpPatternReplace.Controls.wrong_order
#print axioms JsProof.Test262.RegExpPatternReplace.Controls.wrong_fold
#print axioms JsProof.Test262.RegExpPatternReplace.Controls.wrong_global
#print axioms JsProof.Test262.RegExpPatternReplace.Controls.wrong_many
