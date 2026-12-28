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

theorem parts_capture : checked r#"var parts=/a(.)(.)/u[Symbol.match]('ya\uD83D\uDE01z');assert(Array.isArray(parts));assert.sameValue(parts.length,3);assert.sameValue(parts.index,1);assert.sameValue(parts.input,'ya\uD83D\uDE01z');assert.sameValue(parts[0],'a\uD83D\uDE01z');assert.sameValue(parts[1],'\uD83D\uDE01');assert.sameValue(parts[2],'z');"# = some true := by kernel_rfl

theorem parts_advance : checked r#"var parts=/^|\uDE01/gu[Symbol.match]('\uD83D\uDE01Z');assert(Array.isArray(parts));assert.sameValue(parts.length,1);assert.sameValue(parts[0],'');"# = some true := by kernel_rfl

theorem parts_separate : checked r#"var parts=/./gu[Symbol.match]('\uD83D\uDE01a\uD83D\uDE01');assert(Array.isArray(parts));assert.sameValue(parts.length,3);assert.sameValue(parts[0],'\uD83D\uDE01');assert.sameValue(parts[1],'a');assert.sameValue(parts[2],'\uD83D\uDE01');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpUnicodeMatch.Controls

#print axioms JsProof.Test262.RegExpUnicodeMatch.Controls.parts_capture
#print axioms JsProof.Test262.RegExpUnicodeMatch.Controls.parts_advance
#print axioms JsProof.Test262.RegExpUnicodeMatch.Controls.parts_separate
