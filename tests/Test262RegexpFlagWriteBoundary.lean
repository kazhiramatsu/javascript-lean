import Test262RegexpFlagWrite
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegexpFlagWrite.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem shape : accepted "var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/[q]/;var was=rr.sticky;verifyNotWritable(rr,'sticky','sticky','off');assert.sameValue(rr.sticky,was);" = false := by kernel_rfl

theorem empty_arm : accepted "var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/x||y/;var was=rr.sticky;verifyNotWritable(rr,'sticky','sticky','off');assert.sameValue(rr.sticky,was);" = false := by kernel_rfl

theorem unterminated : accepted "var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/v;var was=rr.sticky;verifyNotWritable(rr,'sticky','sticky','off');assert.sameValue(rr.sticky,was);" = false := by kernel_rfl

theorem duplicate : accepted "var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/v/yy;var was=rr.sticky;verifyNotWritable(rr,'sticky','sticky','off');assert.sameValue(rr.sticky,was);" = false := by kernel_rfl

theorem uv : accepted "var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/v/vu;var was=rr.sticky;verifyNotWritable(rr,'sticky','sticky','off');assert.sameValue(rr.sticky,was);" = false := by kernel_rfl

theorem line : accepted "var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/v\nx/;var was=rr.sticky;verifyNotWritable(rr,'sticky','sticky','off');assert.sameValue(rr.sticky,was);" = false := by kernel_rfl

theorem unsupported : accepted "var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/\\b/g;var was=rr.sticky;verifyNotWritable(rr,'sticky','sticky','off');assert.sameValue(rr.sticky,was);" = false := by kernel_rfl

theorem different_verify : accepted "var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/v|w/dy;var was=rr.sticky;verifyNotWritable(rr,'sticky','global','off');assert.sameValue(rr.sticky,was);" = false := by kernel_rfl

theorem unknown : accepted "var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/v|w/dy;var was=rr.flags;verifyNotWritable(rr,'sticky','sticky','off');assert.sameValue(rr.sticky,was);" = false := by kernel_rfl

theorem owner : accepted "var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/v|w/dy;var was=rr.sticky;verifyNotWritable(proto,'sticky','sticky','off');assert.sameValue(rr.sticky,was);" = false := by kernel_rfl

theorem shadow : accepted "var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/v|w/dy;var verifyNotWritable=rr.sticky;verifyNotWritable(rr,'sticky','sticky','off');assert.sameValue(rr.sticky,verifyNotWritable);" = false := by kernel_rfl

theorem read_alias : accepted "var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/v|w/dy;var was=proto.sticky;verifyNotWritable(rr,'sticky','sticky','off');assert.sameValue(rr.sticky,was);" = false := by kernel_rfl

theorem incomplete : accepted "var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/v|w/dy;var was=rr.sticky;verifyNotWritable(rr,'sticky','sticky');assert.sameValue(rr.sticky,was);" = false := by kernel_rfl

theorem trail : accepted "var proto=RegExp.prototype;assert.sameValue(proto.hasOwnProperty('sticky'),true);var rr=/v|w/dy;var was=rr.sticky;verifyNotWritable(rr,'sticky','sticky','off');assert.sameValue(rr.sticky,was);rr.sticky=true;" = false := by kernel_rfl

end JsProof.Test262.RegexpFlagWrite.Boundary

#print axioms JsProof.Test262.RegexpFlagWrite.Boundary.shape
#print axioms JsProof.Test262.RegexpFlagWrite.Boundary.empty_arm
#print axioms JsProof.Test262.RegexpFlagWrite.Boundary.unterminated
#print axioms JsProof.Test262.RegexpFlagWrite.Boundary.duplicate
#print axioms JsProof.Test262.RegexpFlagWrite.Boundary.uv
#print axioms JsProof.Test262.RegexpFlagWrite.Boundary.line
#print axioms JsProof.Test262.RegexpFlagWrite.Boundary.unsupported
#print axioms JsProof.Test262.RegexpFlagWrite.Boundary.different_verify
#print axioms JsProof.Test262.RegexpFlagWrite.Boundary.unknown
#print axioms JsProof.Test262.RegexpFlagWrite.Boundary.owner
#print axioms JsProof.Test262.RegexpFlagWrite.Boundary.shadow
#print axioms JsProof.Test262.RegexpFlagWrite.Boundary.read_alias
#print axioms JsProof.Test262.RegexpFlagWrite.Boundary.incomplete
#print axioms JsProof.Test262.RegexpFlagWrite.Boundary.trail
