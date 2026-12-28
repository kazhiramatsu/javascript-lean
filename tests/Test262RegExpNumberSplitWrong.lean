import Test262RegExpNumberSplit
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpNumberSplit.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_round : checked r#"var sep = /2/; Number.prototype.split = String.prototype.split; var out = (42.00000000000000000001234).split(sep); assert.sameValue(typeof out, "object"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 2); assert.sameValue(out[0], "4"); assert.sameValue(out[1], ".00000000000000000001234");"# = some false := by kernel_rfl

theorem wrong_limit : checked r#"var sep = /00/g; Number.prototype.split = String.prototype.split; var out = (1001001).split(sep, eval("2")); assert.sameValue(typeof out, "object"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 3); assert.sameValue(out[0], "1"); assert.sameValue(out[1], "1"); assert.sameValue(out[2], "1");"# = some false := by kernel_rfl

theorem wrong_lost : checked r#"var sep = /\./; Number.prototype.split = String.prototype.split; var out = (1.2).split(sep); assert.sameValue(typeof out, "object"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 1); assert.sameValue(out[0], "1");"# = some false := by kernel_rfl

theorem wrong_zero : checked r#"var sep = /0/; Number.prototype.split = String.prototype.split; var out = (-0).split(sep); assert.sameValue(typeof out, "object"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 2); assert.sameValue(out[0], "-"); assert.sameValue(out[1], "");"# = some false := by kernel_rfl

end JsProof.Test262.RegExpNumberSplit.Controls

#print axioms JsProof.Test262.RegExpNumberSplit.Controls.wrong_round
#print axioms JsProof.Test262.RegExpNumberSplit.Controls.wrong_limit
#print axioms JsProof.Test262.RegExpNumberSplit.Controls.wrong_lost
#print axioms JsProof.Test262.RegExpNumberSplit.Controls.wrong_zero
