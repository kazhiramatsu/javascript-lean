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

theorem field_choices : checked r#"var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/v|w/dy;var was=rr.sticky;verifyNotWritable(rr,'sticky','sticky','off');assert.sameValue(rr.sticky,was);"# = some true := by kernel_rfl

theorem field_boundary : checked r#"var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/$|^|x/;var was=rr.sticky;verifyNotWritable(rr,'sticky','sticky','off');assert.sameValue(rr.sticky,was);"# = some true := by kernel_rfl

theorem field_esc : checked r#"var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/\r|\t/y;var was=rr.sticky;verifyNotWritable(rr,'sticky','sticky','off');assert.sameValue(rr.sticky,was);"# = some true := by kernel_rfl

theorem field_nonzero : checked r#"var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/q/;var was=rr.sticky;verifyNotWritable(rr,'sticky','sticky',0);assert.sameValue(rr.sticky,was);"# = some true := by kernel_rfl

theorem field_wrong : checked r#"var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/2/y;var was=rr.sticky;verifyWritable(rr,'sticky','sticky','changed');assert.sameValue(rr.sticky,was);"# = some false := by kernel_rfl

theorem field_false : checked r#"var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/6/y;var was=rr.sticky;verifyNotWritable(rr,'sticky','sticky','new');assert.sameValue(rr.sticky,false);"# = some false := by kernel_rfl

end JsProof.Test262.RegexpFlagWrite.Controls

#print axioms JsProof.Test262.RegexpFlagWrite.Controls.field_choices
#print axioms JsProof.Test262.RegexpFlagWrite.Controls.field_boundary
#print axioms JsProof.Test262.RegexpFlagWrite.Controls.field_esc
#print axioms JsProof.Test262.RegexpFlagWrite.Controls.field_nonzero
#print axioms JsProof.Test262.RegexpFlagWrite.Controls.field_wrong
#print axioms JsProof.Test262.RegexpFlagWrite.Controls.field_false
