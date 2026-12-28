import Test262RegExpLegacyBehind
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpLegacyBehind.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_order : checked r#"assert(/(?<=\kz)b/.test("zkb"));"# = some false := by kernel_rfl

theorem wrong_consumption : checked r#"assert(/a(?<=a)a/.test("a"));"# = some false := by kernel_rfl

theorem wrong_begin : checked r#"assert(/(?<=a)a/.test("a"));"# = some false := by kernel_rfl

theorem wrong_negate : checked r#"assert(!/(?<!\k<a>)\k<a>/.test("k<a>"));"# = some false := by kernel_rfl

end JsProof.Test262.RegExpLegacyBehind.Controls

#print axioms JsProof.Test262.RegExpLegacyBehind.Controls.wrong_order
#print axioms JsProof.Test262.RegExpLegacyBehind.Controls.wrong_consumption
#print axioms JsProof.Test262.RegExpLegacyBehind.Controls.wrong_begin
#print axioms JsProof.Test262.RegExpLegacyBehind.Controls.wrong_negate
