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

theorem scalar_find : checked r#"assert.sameValue(/x/v[Symbol.search]('\uD83D\uDE01x'),2);"# = some true := by kernel_rfl

theorem scalar_miss : checked r#"assert.sameValue(/\uDE01/u[Symbol.search]('x\uD83D\uDE01'),-1);"# = some true := by kernel_rfl

theorem scalar_advance : checked r#"var output=/^|\uDE01/gu[Symbol.replace]('\uD83D\uDE01a','*');assert.sameValue(output,'*\uD83D\uDE01a');"# = some true := by kernel_rfl

theorem scalar_capture : checked r#"var output=/(.)(.)/u[Symbol.replace]('\uD83D\uDE01z','$2$1');assert.sameValue(output,'z\uD83D\uDE01');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpUnicodeMatch.Controls

#print axioms JsProof.Test262.RegExpUnicodeMatch.Controls.scalar_find
#print axioms JsProof.Test262.RegExpUnicodeMatch.Controls.scalar_miss
#print axioms JsProof.Test262.RegExpUnicodeMatch.Controls.scalar_advance
#print axioms JsProof.Test262.RegExpUnicodeMatch.Controls.scalar_capture
