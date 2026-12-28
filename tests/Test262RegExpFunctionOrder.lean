import Test262RegExpFunction
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpFunction.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse source ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem order_equal : checked r#"var label; var cue = /a/;
assert.sameValue(cue.test(label), cue.exec(label) !== null, "probe");
function label(){}"# = some true := by kernel_rfl

theorem order_both : checked r#"var label; var cue = /Q/;
assert.sameValue(cue.test(label), cue.exec(label) !== null, "probe");
function label(){}"# = some true := by kernel_rfl

theorem order_sticky : checked r#"var label; var cue = /./y;
assert.sameValue(cue.test(label), cue.exec(label) !== null, "probe");
function label(){}"# = some true := by kernel_rfl

theorem order_match : checked r#"var label; var cue = /n/g;
assert.sameValue(cue.test(label), cue.exec(label) !== null, "probe");
function label(){}"# = some true := by kernel_rfl

end JsProof.Test262.RegExpFunction.Controls

#print axioms JsProof.Test262.RegExpFunction.Controls.order_equal
#print axioms JsProof.Test262.RegExpFunction.Controls.order_both
#print axioms JsProof.Test262.RegExpFunction.Controls.order_sticky
#print axioms JsProof.Test262.RegExpFunction.Controls.order_match
