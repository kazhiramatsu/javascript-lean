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

theorem rule_lazy : checked r#"assert.sameValue("abac".replace(/(a.*?a)/,"<$1>"),"<aba>c");"# = some true := by kernel_rfl

theorem rule_fold : checked r#"assert.sameValue("C".replace(/[\x80-\xff]/i,"?"),"C");"# = some true := by kernel_rfl

theorem rule_miss : checked r#"assert.sameValue("La".replace(/(q)/g,"$$$1"),"La");"# = some true := by kernel_rfl

theorem rule_capture : checked r#"assert.sameValue("aBc".replace(/(a(b))c/i,"$2:$1"),"B:aB");"# = some true := by kernel_rfl

theorem rule_zero : checked r#"assert.sameValue("a".replace(/(b*)/g,"<>"),"<>a<>");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpPatternReplace.Controls

#print axioms JsProof.Test262.RegExpPatternReplace.Controls.rule_lazy
#print axioms JsProof.Test262.RegExpPatternReplace.Controls.rule_fold
#print axioms JsProof.Test262.RegExpPatternReplace.Controls.rule_miss
#print axioms JsProof.Test262.RegExpPatternReplace.Controls.rule_capture
#print axioms JsProof.Test262.RegExpPatternReplace.Controls.rule_zero
