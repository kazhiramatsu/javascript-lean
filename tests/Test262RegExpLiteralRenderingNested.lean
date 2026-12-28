import Test262RegExpLiteralRendering
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLiteralRendering.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem nested_eval : checked r#"assert.sameValue(eval("/m\u180e/").source, "m\u180e");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLiteralRendering.Controls

#print axioms JsProof.Test262.RegExpLiteralRendering.Controls.nested_eval
