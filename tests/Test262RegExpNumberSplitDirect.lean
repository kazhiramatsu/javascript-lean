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

theorem direct_digits : checked r#"var sep = /\u0034\u0034/g; Number.prototype.split = String.prototype.split; var out = (2544.11).split(sep); assert.sameValue(typeof out, "object"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 2); assert.sameValue(out[0], "25"); assert.sameValue(out[1], ".11");"# = some true := by kernel_rfl

theorem direct_zero : checked r#"var sep = /0/; Number.prototype.split = String.prototype.split; var out = (-0).split(sep); assert.sameValue(typeof out, "object"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 2); assert.sameValue(out[0], ""); assert.sameValue(out[1], "");"# = some true := by kernel_rfl

theorem direct_precision : checked r#"var sep = /-/; Number.prototype.split = String.prototype.split; var out = (-7.700000000000000000000001234).split(sep); assert.sameValue(typeof out, "object"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 2); assert.sameValue(out[0], ""); assert.sameValue(out[1], "7.7");"# = some true := by kernel_rfl

theorem direct_dot : checked r#"var sep = /\./; Number.prototype.split = String.prototype.split; var out = (0.1).split(sep); assert.sameValue(typeof out, "object"); assert.sameValue(out.constructor, Array); assert.sameValue(out.length, 2); assert.sameValue(out[0], "0"); assert.sameValue(out[1], "1");"# = some true := by kernel_rfl

end JsProof.Test262.RegExpNumberSplit.Controls

#print axioms JsProof.Test262.RegExpNumberSplit.Controls.direct_digits
#print axioms JsProof.Test262.RegExpNumberSplit.Controls.direct_zero
#print axioms JsProof.Test262.RegExpNumberSplit.Controls.direct_precision
#print axioms JsProof.Test262.RegExpNumberSplit.Controls.direct_dot
