import Test262DescriptorFlow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorFlow.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (DescriptorFlow.parse ts).isSome

theorem excluded_missing_sentinel : admitted r#"var out = {}; Object.defineProperty(out, "p", {value: 2}); try { Object.defineProperty(out, "p", {value: 3}); } catch (fault) { assert(fault instanceof TypeError); assert.sameValue(out.p, 2); }"# = false := by kernel_rfl
theorem excluded_shadow_catch : admitted r#"var out = {}; Object.defineProperty(out, "p", {value: 2}); try { Object.defineProperty(out, "p", {value: 3}); throw new Test262Error("unexpected success"); } catch (fault) { assert(fault instanceof TypeError); assert.sameValue(fault, 2); }"# = false := by kernel_rfl
theorem excluded_wrong_filter : admitted r#"var out = {}; Object.defineProperty(out, "p", {value: 2}); try { Object.defineProperty(out, "p", {value: 3}); throw new Test262Error("unexpected success"); } catch (fault) { assert(fault instanceof RangeError); assert.sameValue(out.p, 2); }"# = false := by kernel_rfl
theorem excluded_bad_break : admitted r#"var out = {front: 1, mid: 2, end: 3}; var seen = false; for(var p in out) {if ("mid" === p) {seen = true; break outer;}} assert(seen); assert.sameValue(p, "mid");"# = false := by kernel_rfl
theorem excluded_bad_op : admitted r#"var out = {front: 1, mid: 2, end: 3}; var seen = false; for(var p in out) {if ("mid" = = = p) {seen = true; break;}} assert(seen); assert.sameValue(p, "mid");"# = false := by kernel_rfl
theorem excluded_unsupported_tail : admitted r#"var out = {}; assert.throws(TypeError, function() { Object.defineProperty(out, "p", {value:1}); Object.defineProperty(out, "p", {value:2}); eval("1"); }); assert.sameValue(out.p, 1); assert.sameValue(out.more, undefined);"# = false := by kernel_rfl
theorem excluded_suffix_read : admitted r#"var items = []; Object.defineProperties(items,{note:{value:2}}); if (items.length !== 0) { throw new Test262Error("bad length " + items.length); } unexpected("# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorFlow.Boundary.excluded_missing_sentinel
#print axioms JsProof.Test262.DescriptorFlow.Boundary.excluded_shadow_catch
#print axioms JsProof.Test262.DescriptorFlow.Boundary.excluded_wrong_filter
#print axioms JsProof.Test262.DescriptorFlow.Boundary.excluded_bad_break
#print axioms JsProof.Test262.DescriptorFlow.Boundary.excluded_bad_op
#print axioms JsProof.Test262.DescriptorFlow.Boundary.excluded_unsupported_tail
#print axioms JsProof.Test262.DescriptorFlow.Boundary.excluded_suffix_read

end JsProof.Test262.DescriptorFlow.Boundary
