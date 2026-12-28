import Test262RegExpDelimiter
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpDelimiter.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_anchor : checked r#"assert(/\b[\b]/.test("\b"));"# = some false := by kernel_rfl

theorem bad_literal : checked r#"assert(/[\b]/.test("b"));"# = some false := by kernel_rfl

theorem bad_slash : checked r#"assert.sameValue(/x\/y/.exec("0x/y").index,0);"# = some false := by kernel_rfl

theorem bad_range : checked r#"assert(/[\b-A]/.test("B"));"# = some false := by kernel_rfl

theorem bad_look : checked r#"assert(/x(?=\:)/.test("x;"));"# = some false := by kernel_rfl

end JsProof.Test262.RegExpDelimiter.Controls

#print axioms JsProof.Test262.RegExpDelimiter.Controls.bad_anchor
#print axioms JsProof.Test262.RegExpDelimiter.Controls.bad_literal
#print axioms JsProof.Test262.RegExpDelimiter.Controls.bad_slash
#print axioms JsProof.Test262.RegExpDelimiter.Controls.bad_range
#print axioms JsProof.Test262.RegExpDelimiter.Controls.bad_look
