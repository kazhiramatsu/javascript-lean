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

theorem edge_start : checked r#"assert.compareArray("ab".split(/^/), ["ab"]);"# = some true := by kernel_rfl

theorem edge_lazy : checked r#"assert.compareArray("b".split(/.*?/), ["b"]);"# = some true := by kernel_rfl

theorem edge_empty : checked r#"assert.compareArray("f".split(/()/), ["f"]);"# = some true := by kernel_rfl

theorem edge_empty_input : checked r#"assert.compareArray("".split(/^/), []);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpTextSeparator.Controls

#print axioms JsProof.Test262.RegExpTextSeparator.Controls.edge_start
#print axioms JsProof.Test262.RegExpTextSeparator.Controls.edge_lazy
#print axioms JsProof.Test262.RegExpTextSeparator.Controls.edge_empty
#print axioms JsProof.Test262.RegExpTextSeparator.Controls.edge_empty_input
