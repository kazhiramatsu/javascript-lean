import Test262RegExpTextSeparator
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpTextSeparator.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem esc_short : checked r#"assert.compareArray("yx".split(/\x/), ["y",""]);"# = some true := by kernel_rfl

theorem esc_named : checked r#"assert.compareArray("q".split(/\k<t>/), ["q"]);"# = some true := by kernel_rfl

theorem esc_digit : checked r#"assert.compareArray("7dd".split(/\ddd/), ["",""]);"# = some true := by kernel_rfl

theorem esc_negative : checked r#"assert.compareArray("w".split(/[^]/), ["",""]);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpTextSeparator.Controls

#print axioms JsProof.Test262.RegExpTextSeparator.Controls.esc_short
#print axioms JsProof.Test262.RegExpTextSeparator.Controls.esc_named
#print axioms JsProof.Test262.RegExpTextSeparator.Controls.esc_digit
#print axioms JsProof.Test262.RegExpTextSeparator.Controls.esc_negative
