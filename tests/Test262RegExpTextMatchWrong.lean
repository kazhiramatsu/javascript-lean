import Test262RegExpTextMatch
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpTextMatch.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_pairs : checked r#"const sample = '𠀀a💕';
function results(r) { return RegExp.prototype[Symbol.match].call(r, sample); }
assert.compareArray(results(/./g), ["𠀀", "a", "💕"]);"# = some false := by kernel_rfl

theorem wrong_null : checked r#"const sample = '𠀀a💕';
function results(r) { return RegExp.prototype[Symbol.match].call(r, sample); }
assert.sameValue(results(/./v), null);"# = some false := by kernel_rfl

theorem wrong_mixed : checked r#"const sample = '𠀀a💕';
function results(r) { return RegExp.prototype[Symbol.match].call(r, sample); }
assert.compareArray(results(/./gv), ["\uD840","\uDC00","a","\uD83D","\uDC95"]);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpTextMatch.Controls

#print axioms JsProof.Test262.RegExpTextMatch.Controls.wrong_pairs
#print axioms JsProof.Test262.RegExpTextMatch.Controls.wrong_null
#print axioms JsProof.Test262.RegExpTextMatch.Controls.wrong_mixed
