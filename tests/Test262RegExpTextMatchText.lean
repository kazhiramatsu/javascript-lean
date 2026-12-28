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

theorem text_units : checked r#"const sample = '𠀀a💕';
function results(r) { return RegExp.prototype[Symbol.match].call(r, sample); }
assert.compareArray(results(/./g), ["\uD840","\uDC00","a","\uD83D","\uDC95"]);
assert.compareArray(results(/./gu), ["𠀀", "a", "💕"]);
assert.sameValue(results(/q/v), null);"# = some true := by kernel_rfl

theorem text_table : checked r#"const sample = '𠀀a💕';
function results(r) { return RegExp.prototype[Symbol.match].call(r, sample); }
assert.compareArray(results(/\p{Script=Han}/gv), ['𠀀'], "Han");
assert.compareArray(results(/\P{sc=Hani}/gu), ['a','💕']);"# = some true := by kernel_rfl

theorem text_class : checked r#"const sample = '𠀀a💕';
function results(r) { return RegExp.prototype[Symbol.match].call(r, sample); }
assert.compareArray(results(/[💕界]/u), ['💕']);
assert.compareArray(results(/[a💕]/v), ['a']);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpTextMatch.Controls

#print axioms JsProof.Test262.RegExpTextMatch.Controls.text_units
#print axioms JsProof.Test262.RegExpTextMatch.Controls.text_table
#print axioms JsProof.Test262.RegExpTextMatch.Controls.text_class
