import Test262RegexpFlagWrite
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegexpFlagWrite.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem echo_same : checked r#"var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/v/y;var was=rr.sticky;verifyNotWritable(rr,'sticky','sticky',true);assert.sameValue(rr.sticky,was);"# = some false := by kernel_rfl

theorem echo_same_negative : checked r#"var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/v/d;var was=rr.sticky;verifyNotWritable(rr,'sticky','sticky',false);assert.sameValue(rr.sticky,was);"# = some false := by kernel_rfl

theorem echo_positive : checked r#"var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/v/yd;var was=rr.sticky;verifyWritable(rr,'sticky','sticky',true);assert.sameValue(rr.sticky,was);"# = some true := by kernel_rfl

theorem echo_unchanged : checked r#"var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/m/;var was=rr.sticky;verifyWritable(rr,'sticky','sticky',false);assert.sameValue(rr.sticky,false);"# = some true := by kernel_rfl

theorem echo_diff : checked r#"var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/m/u;var was=rr.sticky;verifyWritable(rr,'sticky','sticky',true);assert.sameValue(rr.sticky,was);"# = some false := by kernel_rfl

end JsProof.Test262.RegexpFlagWrite.Controls

#print axioms JsProof.Test262.RegexpFlagWrite.Controls.echo_same
#print axioms JsProof.Test262.RegexpFlagWrite.Controls.echo_same_negative
#print axioms JsProof.Test262.RegexpFlagWrite.Controls.echo_positive
#print axioms JsProof.Test262.RegexpFlagWrite.Controls.echo_unchanged
#print axioms JsProof.Test262.RegexpFlagWrite.Controls.echo_diff
