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

theorem unit_empty : checked r#"var shortText = "";
assert.sameValue(/\w/.exec(shortText), null);
var value = "";
var rx = /\w/g;
var total = 0;
while (rx.exec(value) !== null) { total++; }
assert.sameValue(value.length, total);"# = some true := by kernel_rfl

theorem unit_digit : checked r#"var shortText = "a";
assert.sameValue(/\d/.exec(shortText), null);
var value = "4" + "9";
var rx = /\d/g;
var total = 0;
while (rx.exec(value) !== null) { total++; }
assert.sameValue(value.length, total);"# = some true := by kernel_rfl

theorem unit_class : checked r#"var value = "ab";
var rx = /[a-c]/g;
var total = 0;
while (rx.exec(value) !== null) { total++; }
assert.sameValue(value.length, total);
var shortText = "Q";
assert.sameValue(/[a-c]/.exec(shortText), null);"# = some true := by kernel_rfl

theorem unit_space : checked r#"var shortText = "!";
assert.sameValue(/\s/.exec(shortText), null);
var value = "\n\t";
var rx = /\s/g;
var total = 0;
while (rx.exec(value) !== null) { total++; }
assert.sameValue(value.length, total);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSweep.Controls

#print axioms JsProof.Test262.RegExpSweep.Controls.unit_empty
#print axioms JsProof.Test262.RegExpSweep.Controls.unit_digit
#print axioms JsProof.Test262.RegExpSweep.Controls.unit_class
#print axioms JsProof.Test262.RegExpSweep.Controls.unit_space
