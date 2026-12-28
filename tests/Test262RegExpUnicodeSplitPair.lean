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

theorem pair_capture : checked r#"var pieces=/(.)/u[Symbol.split]('\uD83D\uDE01');assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'\uD83D\uDE01');assert.sameValue(pieces[2],'');"# = some true := by kernel_rfl

theorem pair_low : checked r#"var pieces=/\uDE01/u[Symbol.split]('\uD83D\uDE01a');assert(Array.isArray(pieces));assert.sameValue(pieces.length,1);assert.sameValue(pieces[0],'\uD83D\uDE01a');"# = some true := by kernel_rfl

theorem pair_lead : checked r#"var pieces=/\uD83D/u[Symbol.split]('\uD83D\uDE01b');assert(Array.isArray(pieces));assert.sameValue(pieces.length,1);assert.sameValue(pieces[0],'\uD83D\uDE01b');"# = some true := by kernel_rfl

theorem pair_units : checked r#"var pieces=/\uD83D\uDE01/v[Symbol.split]('x\uD83D\uDE01y');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'x');assert.sameValue(pieces[1],'y');"# = some true := by kernel_rfl

theorem pair_lone : checked r#"var pieces=/\uDE01/u[Symbol.split]('a\uDE01y');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'a');assert.sameValue(pieces[1],'y');"# = some true := by kernel_rfl

theorem pair_width : checked r#"var pieces=/a(.)/u[Symbol.split]('a\uD83D\uDE01b');assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'\uD83D\uDE01');assert.sameValue(pieces[2],'b');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpUnicodeSplit.Controls

#print axioms JsProof.Test262.RegExpUnicodeSplit.Controls.pair_capture
#print axioms JsProof.Test262.RegExpUnicodeSplit.Controls.pair_low
#print axioms JsProof.Test262.RegExpUnicodeSplit.Controls.pair_lead
#print axioms JsProof.Test262.RegExpUnicodeSplit.Controls.pair_units
#print axioms JsProof.Test262.RegExpUnicodeSplit.Controls.pair_lone
#print axioms JsProof.Test262.RegExpUnicodeSplit.Controls.pair_width
