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

theorem abrupt_direct : checked r#"function stop(){throw new Test262Error();}assert.throws(Test262Error,function(){'qxx'.replaceAll('x',stop);});"# = some true := by kernel_rfl

theorem abrupt_return : checked r#"function wrapped(){return {toString(){throw new Test262Error();}}}assert.throws(Test262Error,function(){'qxx'.replaceAll('x',wrapped);});"# = some true := by kernel_rfl

theorem abrupt_second : checked r#"function token(){return {toString(){return Symbol();}};}assert.throws(TypeError,function(){'qxx'.replaceAll('x',token);});"# = some true := by kernel_rfl

theorem abrupt_kind : checked r#"function token(){return {toString(){return Symbol();}};}assert.throws(Test262Error,function(){'qxx'.replaceAll('x',token);});"# = some false := by kernel_rfl

theorem abrupt_again : checked r#"function stop(){throw new Test262Error();}assert.throws(Test262Error,function(){'qxx'.replace('x',stop);});function token(){return {toString(){return Symbol();}};}assert.throws(TypeError,function(){'qxx'.replaceAll('x',token);});assert.throws(Test262Error,function(){'qxx'.replaceAll('x',stop);});"# = some true := by kernel_rfl

theorem abrupt_no_throw : checked r#"function stop(){throw new Test262Error();}assert.throws(Test262Error,function(){'qxx'.replaceAll('z',stop);});"# = some false := by kernel_rfl

end JsProof.Test262.StringCallback.Controls

#print axioms JsProof.Test262.StringCallback.Controls.abrupt_direct
#print axioms JsProof.Test262.StringCallback.Controls.abrupt_return
#print axioms JsProof.Test262.StringCallback.Controls.abrupt_second
#print axioms JsProof.Test262.StringCallback.Controls.abrupt_kind
#print axioms JsProof.Test262.StringCallback.Controls.abrupt_again
#print axioms JsProof.Test262.StringCallback.Controls.abrupt_no_throw
