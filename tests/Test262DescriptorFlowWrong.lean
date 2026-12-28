import Test262DescriptorFlow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorFlow.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorFlow.parse ts
  return DescriptorFlow.check m helper p

theorem wrong_key : checked .both false r#"var out = {front: 1, mid: 2, end: 3}; var seen = false; for(var p in out) {if ("mid" === p) {seen = true; break;}} assert(seen); assert.sameValue(p, "end");"# = some false := by kernel_rfl
theorem wrong_state : checked .both false r#"var out = {}; Object.defineProperty(out, "p", {value: 2}); try { Object.defineProperty(out, "p", {value: 3}); throw new Test262Error("unexpected success"); } catch (fault) { assert(fault instanceof TypeError); assert.sameValue(out.p, 3); }"# = some false := by kernel_rfl
theorem wrong_tail : checked .both false r#"var out = {}; assert.throws(TypeError, function() { Object.defineProperty(out, "p", {value:1}); Object.defineProperty(out, "p", {value:2}); out.more = 9; }); assert.sameValue(out.p, 1); assert.sameValue(out.more, 9);"# = some false := by kernel_rfl
theorem wrong_kind : checked .both false r#"var out = {}; assert.throws(RangeError, function() { Object.defineProperty(out, "p", {value:1}); Object.defineProperty(out, "p", {value:2}); out.more = 9; }); assert.sameValue(out.p, 1); assert.sameValue(out.more, undefined);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorFlow.Wrong.wrong_key
#print axioms JsProof.Test262.DescriptorFlow.Wrong.wrong_state
#print axioms JsProof.Test262.DescriptorFlow.Wrong.wrong_tail
#print axioms JsProof.Test262.DescriptorFlow.Wrong.wrong_kind

end JsProof.Test262.DescriptorFlow.Wrong
