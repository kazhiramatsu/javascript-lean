import Test262RegExpPoint
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpPoint.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_backspace : checked r#"assert(!/[\b]/u.test("\b"));"# = some false := by kernel_rfl

theorem bad_counter : checked r#"assert(/[\b-A]/u.test("C"));"# = some false := by kernel_rfl

theorem bad_pair : checked r#"assert(/[\u0390]/ui.test("\u1fe3"));"# = some false := by kernel_rfl

theorem bad_full : checked r#"assert(/[\ufb05]/ui.test("st"));"# = some false := by kernel_rfl

theorem bad_second : checked r#"assert(/\?/u.test("?"));assert(!/\?/u.test("?"));"# = some false := by kernel_rfl

end JsProof.Test262.RegExpPoint.Controls

#print axioms JsProof.Test262.RegExpPoint.Controls.bad_backspace
#print axioms JsProof.Test262.RegExpPoint.Controls.bad_counter
#print axioms JsProof.Test262.RegExpPoint.Controls.bad_pair
#print axioms JsProof.Test262.RegExpPoint.Controls.bad_full
#print axioms JsProof.Test262.RegExpPoint.Controls.bad_second
