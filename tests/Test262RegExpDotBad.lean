import Test262RegExpDot
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpDot.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_first : checked r#"for(let rx of [/^.$/,/^.$/ms]){assert(rx.test("\u2028"));}"# = some false := by kernel_rfl

theorem bad_second : checked r#"for(let rx of [/^.$/sm,/^.$/m]){assert(rx.test("\n"));}"# = some false := by kernel_rfl

theorem bad_multiline : checked r#"for(let rx of [/^.$/m,/^.$/ms]){assert(rx.test("\uD811\uDCAB"));}"# = some false := by kernel_rfl

theorem bad_last : checked r#"for(let rx of [/^.$/u,/^.$/ms]){assert(rx.test("\ud800"));assert(rx.test("\uD811\uDCAB"));}"# = some false := by kernel_rfl

end JsProof.Test262.RegExpDot.Controls

#print axioms JsProof.Test262.RegExpDot.Controls.bad_first
#print axioms JsProof.Test262.RegExpDot.Controls.bad_second
#print axioms JsProof.Test262.RegExpDot.Controls.bad_multiline
#print axioms JsProof.Test262.RegExpDot.Controls.bad_last
