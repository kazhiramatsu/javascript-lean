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

theorem wrong_empty : checked r#"assert.compareArray("u".split(/^/), ["","u"]);"# = some false := by kernel_rfl

theorem wrong_one : checked r#"assert.compareArray("u".split(/./), ["u"]);"# = some false := by kernel_rfl

theorem wrong_capture : checked r#"assert.compareArray("=".split(/(=)/), ["",""]);"# = some false := by kernel_rfl

theorem wrong_legacy : checked r#"assert.compareArray("x".split(/\x/), ["x"]);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpTextSeparator.Controls

#print axioms JsProof.Test262.RegExpTextSeparator.Controls.wrong_empty
#print axioms JsProof.Test262.RegExpTextSeparator.Controls.wrong_one
#print axioms JsProof.Test262.RegExpTextSeparator.Controls.wrong_capture
#print axioms JsProof.Test262.RegExpTextSeparator.Controls.wrong_legacy
