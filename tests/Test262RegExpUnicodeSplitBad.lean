import Test262RegExpUnicodeSplit
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpUnicodeSplit.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_length : checked r#"var pieces=/./u[Symbol.split]('\uD83D\uDE01');assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'');assert.sameValue(pieces[2],'');"# = some false := by kernel_rfl

theorem bad_lone : checked r#"var pieces=/\uDE01/u[Symbol.split]('\uD83D\uDE01');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'\uD83D');assert.sameValue(pieces[1],'');"# = some false := by kernel_rfl

theorem bad_truncated : checked r#"var pieces=/(.)/u[Symbol.split]('\uD83D\uDE01');assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'\uD83D');assert.sameValue(pieces[2],'');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpUnicodeSplit.Controls

#print axioms JsProof.Test262.RegExpUnicodeSplit.Controls.bad_length
#print axioms JsProof.Test262.RegExpUnicodeSplit.Controls.bad_lone
#print axioms JsProof.Test262.RegExpUnicodeSplit.Controls.bad_truncated
