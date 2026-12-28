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

theorem direct_more : checked r#"if (/k/.source !== "k") { throw new Test262Error("first"); }
if (/x;/.source !== "x;") { throw new Test262Error("next"); }"# = some true := by kernel_rfl

theorem direct_legacy : checked r#"if (/\ /.source !== "\\ ") { throw new Test262Error("space"); }"# = some true := by kernel_rfl

theorem direct_raw : checked r#"assert.sameValue(/m᠎/.source, "m\u180e");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpLiteralRendering.Controls

#print axioms JsProof.Test262.RegExpLiteralRendering.Controls.direct_more
#print axioms JsProof.Test262.RegExpLiteralRendering.Controls.direct_legacy
#print axioms JsProof.Test262.RegExpLiteralRendering.Controls.direct_raw
