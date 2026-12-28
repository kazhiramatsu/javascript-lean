import Test262RegExpCodePoint
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCodePoint.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_halves : checked r#"assert(/^[\ud83d\ude00]$/u.test("\ude00"));"# = some false := by kernel_rfl

theorem wrong_ascii : checked r#"assert(/\u212A/i.test("k"));"# = some false := by kernel_rfl

theorem wrong_length : checked r#"assert(/^..$/u.test("😀"));"# = some false := by kernel_rfl

theorem wrong_set : checked r#"assert(/^[^😀]$/u.test("😀"));"# = some false := by kernel_rfl

theorem wrong_case : checked r#"assert.sameValue(/\u212A/iu.test("K"),false);"# = some false := by kernel_rfl

theorem wrong_escape : checked r#"assert(/\u{41}/u.test("u"));"# = some false := by kernel_rfl

end JsProof.Test262.RegExpCodePoint.Controls

#print axioms JsProof.Test262.RegExpCodePoint.Controls.wrong_halves
#print axioms JsProof.Test262.RegExpCodePoint.Controls.wrong_ascii
#print axioms JsProof.Test262.RegExpCodePoint.Controls.wrong_length
#print axioms JsProof.Test262.RegExpCodePoint.Controls.wrong_set
#print axioms JsProof.Test262.RegExpCodePoint.Controls.wrong_case
#print axioms JsProof.Test262.RegExpCodePoint.Controls.wrong_escape
