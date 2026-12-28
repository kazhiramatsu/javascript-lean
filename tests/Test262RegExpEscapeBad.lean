import Test262RegExpEscape
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpEscape.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_first : checked r#"assert.sameValue(RegExp.escape('A5'),'A5','derived');"# = some false := by kernel_rfl

theorem bad_other : checked r#"assert.sameValue(RegExp.escape('_x'),'_\\x78','derived');"# = some false := by kernel_rfl

theorem bad_padded : checked r#"assert.sameValue(RegExp.escape('\u00a0'),'\\xA0','derived');"# = some false := by kernel_rfl

theorem bad_split : checked r#"assert.sameValue(RegExp.escape('\uD83A\uDD00'),'\\ud83a\\udd00','derived');"# = some false := by kernel_rfl

theorem bad_repaired : checked r#"assert.sameValue(RegExp.escape('\uD800'),'\ufffd','derived');"# = some false := by kernel_rfl

theorem bad_tail : checked r#"assert.sameValue(RegExp.escape('_'),'x');assert.sameValue(RegExp.escape('9'),'\\x39','derived');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpEscape.Controls

#print axioms JsProof.Test262.RegExpEscape.Controls.bad_first
#print axioms JsProof.Test262.RegExpEscape.Controls.bad_other
#print axioms JsProof.Test262.RegExpEscape.Controls.bad_padded
#print axioms JsProof.Test262.RegExpEscape.Controls.bad_split
#print axioms JsProof.Test262.RegExpEscape.Controls.bad_repaired
#print axioms JsProof.Test262.RegExpEscape.Controls.bad_tail
