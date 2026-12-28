import Test262RegExpTextSearch
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpTextSearch.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_points : checked r#"const subject = '𠀀a👩‍👧';
function locate(rx) { return RegExp.prototype[Symbol.search].call(rx, subject); }
assert.sameValue(locate(/a/v), 1);"# = some false := by kernel_rfl

theorem wrong_script : checked r#"const subject = '𠀀a👩‍👧';
function locate(rx) { return RegExp.prototype[Symbol.search].call(rx, subject); }
assert.sameValue(locate(/\p{Script=Han}/u), -1);"# = some false := by kernel_rfl

theorem wrong_set : checked r#"const subject = '𠀀a👩‍👧';
function locate(rx) { return RegExp.prototype[Symbol.search].call(rx, subject); }
assert.sameValue(locate(/[👸]/v), 3);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpTextSearch.Controls

#print axioms JsProof.Test262.RegExpTextSearch.Controls.wrong_points
#print axioms JsProof.Test262.RegExpTextSearch.Controls.wrong_script
#print axioms JsProof.Test262.RegExpTextSearch.Controls.wrong_set
