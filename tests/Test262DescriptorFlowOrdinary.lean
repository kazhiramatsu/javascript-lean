import Test262DescriptorFlow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorFlow.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorFlow.parse ts
  return DescriptorFlow.check m helper p

theorem stop_key : checked .both false r#"var out = {front: 1, mid: 2, end: 3}; var seen = false; for(var p in out) {if ("mid" === p) {seen = true; break;}} assert(seen); assert.sameValue(p, "mid");"# = some true := by kernel_rfl
theorem caught_state : checked .both false r#"var out = {}; Object.defineProperty(out, "p", {value: 2}); try { Object.defineProperty(out, "p", {value: 3}); throw new Test262Error("unexpected success"); } catch (fault) { assert(fault instanceof TypeError); assert.sameValue(out.p, 2); }"# = some true := by kernel_rfl
theorem first_throw : checked .both false r#"var out = {}; assert.throws(TypeError, function() { Object.defineProperty(out, "p", {value:1}); Object.defineProperty(out, "p", {value:2}); out.more = 9; }); assert.sameValue(out.p, 1); assert.sameValue(out.more, undefined);"# = some true := by kernel_rfl
theorem length_stable : checked .both false r#"var items = []; Object.defineProperties(items,{note:{value:2}}); if (items.length !== 0) { throw new Test262Error("bad length " + items.length); }"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorFlow.Ordinary.stop_key
#print axioms JsProof.Test262.DescriptorFlow.Ordinary.caught_state
#print axioms JsProof.Test262.DescriptorFlow.Ordinary.first_throw
#print axioms JsProof.Test262.DescriptorFlow.Ordinary.length_stable

end JsProof.Test262.DescriptorFlow.Ordinary
