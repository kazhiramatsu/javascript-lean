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

theorem hoist_miss : checked r#"var label; var cue = /z/;
assert.sameValue(cue.exec(label), null, "probe");
function label(){}"# = some true := by kernel_rfl

theorem hoist_name : checked r#"var label; var cue = /label/;
assert.sameValue(cue.test(label), true, "probe");
function label(){}"# = some true := by kernel_rfl

theorem hoist_keyword : checked r#"var label; var cue = /^function/;
assert.sameValue(cue.test(label), true, "probe");
function label(){}"# = some true := by kernel_rfl

theorem hoist_comment : checked r#"var label; var cue = /012/;
assert.sameValue(cue.test(label), true, "probe");
function /*012*/ label(){}"# = some true := by kernel_rfl

theorem hoist_line : checked r#"var label; var cue = /n.l/;
assert.sameValue(cue.test(label), false, "probe");
function
label(){}"# = some true := by kernel_rfl

theorem hoist_tail : checked r#"var label; var cue = /812/;
assert.sameValue(cue.exec(label), null, "probe");
function label(){} /*812*/"# = some true := by kernel_rfl

end JsProof.Test262.RegExpFunction.Controls

#print axioms JsProof.Test262.RegExpFunction.Controls.hoist_miss
#print axioms JsProof.Test262.RegExpFunction.Controls.hoist_name
#print axioms JsProof.Test262.RegExpFunction.Controls.hoist_keyword
#print axioms JsProof.Test262.RegExpFunction.Controls.hoist_comment
#print axioms JsProof.Test262.RegExpFunction.Controls.hoist_line
#print axioms JsProof.Test262.RegExpFunction.Controls.hoist_tail
