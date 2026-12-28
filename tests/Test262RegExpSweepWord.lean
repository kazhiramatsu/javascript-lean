import Test262RegExpSweep
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSweep.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem word_forward : checked r#"var shortText = "!";
assert.sameValue(/\w/.exec(shortText), null);
var value = "_7" + "Q";
var rx = /\w/g;
var total = 0;
while (rx.exec(value) !== null) { total++; }
assert.sameValue(value.length, total);"# = some true := by kernel_rfl

theorem word_reverse : checked r#"var value = "\t" + "!";
var rx = /\W/g;
var total = 0;
while (rx.exec(value) !== null) { total++; }
assert.sameValue(value.length, total, "coverage");
var shortText = "Z_";
assert.sameValue(/\W/.exec(shortText), null, "absent");"# = some true := by kernel_rfl

theorem word_surrogate : checked r#"var shortText = "a";
assert.sameValue(/\W/.exec(shortText), null);
var value = "\ud83d\ude00";
var rx = /\W/g;
var total = 0;
while (rx.exec(value) !== null) { total++; }
assert.sameValue(value.length, total);"# = some true := by kernel_rfl

theorem word_control : checked r#"var shortText = "\f\v" + '"';
assert.sameValue(/\w/.exec(shortText), null);
var value = "_";
var rx = /\w/g;
var total = 0;
while (rx.exec(value) !== null) { total++; }
assert.sameValue(value.length, total);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSweep.Controls

#print axioms JsProof.Test262.RegExpSweep.Controls.word_forward
#print axioms JsProof.Test262.RegExpSweep.Controls.word_reverse
#print axioms JsProof.Test262.RegExpSweep.Controls.word_surrogate
#print axioms JsProof.Test262.RegExpSweep.Controls.word_control
