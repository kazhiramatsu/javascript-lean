import Test262RegExpUnicodeMatch
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpUnicodeMatch.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_units : checked r#"var parts=/./gu[Symbol.match]('\uD83D\uDE01');assert(Array.isArray(parts));assert.sameValue(parts.length,2);assert.sameValue(parts[0],'\uD83D');assert.sameValue(parts[1],'\uDE01');"# = some false := by kernel_rfl

theorem bad_find : checked r#"assert.sameValue(/x/u[Symbol.search]('\uD83D\uDE01x'),1);"# = some false := by kernel_rfl

theorem bad_replace : checked r#"var output=/^|\uDE01/gu[Symbol.replace]('\uD83D\uDE01a','*');assert.sameValue(output,'*\uD83D*a');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpUnicodeMatch.Controls

#print axioms JsProof.Test262.RegExpUnicodeMatch.Controls.bad_units
#print axioms JsProof.Test262.RegExpUnicodeMatch.Controls.bad_find
#print axioms JsProof.Test262.RegExpUnicodeMatch.Controls.bad_replace
