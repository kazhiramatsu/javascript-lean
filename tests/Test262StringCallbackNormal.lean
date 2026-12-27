import Test262StringCallback
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringCallback.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem normal_absent : checked r#"function stop(){throw new Test262Error();}assert.sameValue('xx'.replaceAll('xyz',stop),'xx');assert.sameValue('xx'.replaceAll('z',stop),'xx');"# = some true := by kernel_rfl

theorem normal_unexpanded : checked r#"function dollars(){return '$&';}assert.sameValue('xx'.replaceAll('x',dollars),'$&$&');"# = some true := by kernel_rfl

theorem normal_once : checked r#"function dollars(){return '$&';}assert.sameValue('xx'.replace('x',dollars),'$&x');"# = some true := by kernel_rfl

theorem normal_empty : checked r#"function dollars(){return '$&';}assert.sameValue('xx'.replaceAll('',dollars),'$&x$&x$&');"# = some true := by kernel_rfl

theorem normal_fail : checked r#"function dollars(){return '$&';}assert.sameValue('xx'.replaceAll('x',dollars),'xx');"# = some false := by kernel_rfl

theorem normal_wrong_empty : checked r#"function dollars(){return '$&';}assert.sameValue('xx'.replaceAll('',dollars),'$&x$&x');"# = some false := by kernel_rfl

end JsProof.Test262.StringCallback.Controls

#print axioms JsProof.Test262.StringCallback.Controls.normal_absent
#print axioms JsProof.Test262.StringCallback.Controls.normal_unexpanded
#print axioms JsProof.Test262.StringCallback.Controls.normal_once
#print axioms JsProof.Test262.StringCallback.Controls.normal_empty
#print axioms JsProof.Test262.StringCallback.Controls.normal_fail
#print axioms JsProof.Test262.StringCallback.Controls.normal_wrong_empty
