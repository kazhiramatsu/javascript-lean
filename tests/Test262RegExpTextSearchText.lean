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

theorem text_offsets : checked r#"const subject = '𠀀a👩‍👧';
function locate(rx) { return RegExp.prototype[Symbol.search].call(rx, subject); }
assert.sameValue(locate(/a/u), 2);
assert.sameValue(locate(/👧/v), 6, "after joiner");
assert.sameValue(locate(/x/v), -1);"# = some true := by kernel_rfl

theorem text_table : checked r#"const subject = '𠀀a👩‍👧';
function locate(rx) { return RegExp.prototype[Symbol.search].call(rx, subject); }
assert.sameValue(locate(/\p{sc=Han}/v), 0);
assert.sameValue(locate(/\P{Script=Hani}/u), 2);"# = some true := by kernel_rfl

theorem text_units : checked r#"const subject = '𠀀a👩‍👧';
function locate(rx) { return RegExp.prototype[Symbol.search].call(rx, subject); }
assert.sameValue(locate(/a👩/), 2);
assert.sameValue(locate(/[👸‍👧]/v), 5);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpTextSearch.Controls

#print axioms JsProof.Test262.RegExpTextSearch.Controls.text_offsets
#print axioms JsProof.Test262.RegExpTextSearch.Controls.text_table
#print axioms JsProof.Test262.RegExpTextSearch.Controls.text_units
