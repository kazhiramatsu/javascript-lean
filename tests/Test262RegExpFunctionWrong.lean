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

theorem wrong_absent : checked r#"var label; var cue = /undefined/;
assert.sameValue(cue.test(label), true, "probe");
function label(){}"# = some false := by kernel_rfl

theorem wrong_inside : checked r#"var label; var cue = /12|923/;
assert.sameValue(cue.exec(label), null, "probe");
function label(){ /*923*/ }"# = some false := by kernel_rfl

theorem wrong_global : checked r#"var label; var cue = /label/g;
assert.sameValue(cue.test(label), cue.exec(label) !== null, "probe");
function label(){}"# = some false := by kernel_rfl

theorem wrong_sticky : checked r#"var label; var cue = /fun/y;
assert.sameValue(cue.test(label), cue.exec(label) !== null, "probe");
function label(){}"# = some false := by kernel_rfl

theorem wrong_suffix : checked r#"var label; var cue = /012/;
assert.sameValue(cue.test(label), true, "probe");
function label(){} //012"# = some false := by kernel_rfl

end JsProof.Test262.RegExpFunction.Controls

#print axioms JsProof.Test262.RegExpFunction.Controls.wrong_absent
#print axioms JsProof.Test262.RegExpFunction.Controls.wrong_inside
#print axioms JsProof.Test262.RegExpFunction.Controls.wrong_global
#print axioms JsProof.Test262.RegExpFunction.Controls.wrong_sticky
#print axioms JsProof.Test262.RegExpFunction.Controls.wrong_suffix
