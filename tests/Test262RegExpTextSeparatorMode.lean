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

theorem mode_dot : checked r#"assert.compareArray("k".split(/.{1,2}/), ["",""]);"# = some true := by kernel_rfl

theorem mode_nonword : checked r#"assert.compareArray("!".split(/\W/), ["",""]);"# = some true := by kernel_rfl

theorem mode_capture : checked r#"assert.compareArray("-".split(/(-)/), ["","-",""]);"# = some true := by kernel_rfl

theorem mode_unset : checked r#"assert.compareArray("b".split(/(a)?b/), ["",undefined,""]);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpTextSeparator.Controls

#print axioms JsProof.Test262.RegExpTextSeparator.Controls.mode_dot
#print axioms JsProof.Test262.RegExpTextSeparator.Controls.mode_nonword
#print axioms JsProof.Test262.RegExpTextSeparator.Controls.mode_capture
#print axioms JsProof.Test262.RegExpTextSeparator.Controls.mode_unset
