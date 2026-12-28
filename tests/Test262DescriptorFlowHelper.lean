import Test262DescriptorFlow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorFlow.Helper

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorFlow.parse ts
  return DescriptorFlow.check m helper p

theorem caught_helper : checked .both true r#"var out = {}; Object.defineProperty(out, "p", {value: 2}); try { Object.defineProperty(out, "p", {value: 3}); throw new Test262Error("unexpected success"); } catch (fault) { assert(fault instanceof TypeError); verifyProperty(out, "p", {configurable:false, writable:false}); }"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorFlow.Helper.caught_helper

end JsProof.Test262.DescriptorFlow.Helper
