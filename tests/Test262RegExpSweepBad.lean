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

theorem bad_miss : checked r#"var shortText = "!" + "x";
assert.sameValue(/\w/.exec(shortText), null);
var value = "_7" + "Q";
var rx = /\w/g;
var total = 0;
while (rx.exec(value) !== null) { total++; }
assert.sameValue(value.length, total);"# = some false := by kernel_rfl

theorem bad_skipped : checked r#"var shortText = "!";
assert.sameValue(/\w/.exec(shortText), null);
var value = "A!B";
var rx = /\w/g;
var total = 0;
while (rx.exec(value) !== null) { total++; }
assert.sameValue(value.length, total);"# = some false := by kernel_rfl

theorem bad_late : checked r#"var value = "!";
var rx = /\W/g;
var total = 0;
while (rx.exec(value) !== null) { total++; }
assert.sameValue(value.length, total);
var shortText = "?";
assert.sameValue(/\W/.exec(shortText), null);"# = some false := by kernel_rfl

theorem bad_all : checked r#"var shortText = "!";
assert.sameValue(/\w/.exec(shortText), null);
var value = "^-";
var rx = /\w/g;
var total = 0;
while (rx.exec(value) !== null) { total++; }
assert.sameValue(value.length, total);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpSweep.Controls

#print axioms JsProof.Test262.RegExpSweep.Controls.bad_miss
#print axioms JsProof.Test262.RegExpSweep.Controls.bad_skipped
#print axioms JsProof.Test262.RegExpSweep.Controls.bad_late
#print axioms JsProof.Test262.RegExpSweep.Controls.bad_all
