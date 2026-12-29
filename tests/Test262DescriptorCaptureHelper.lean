import Test262DescriptorCapture
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorCapture.Helper

private def checked (s : String) : Option Bool := do
  let .ok ts := DescriptorCapture.lexAll s | none
  let c ← DescriptorCapture.parse ts
  return DescriptorCapture.check true c

theorem capture_absent : checked r#"var frame;(function(){frame=arguments;}());Object.preventExtensions(frame);verifyNotWritable(frame,'mid','empty');assert(!frame.hasOwnProperty('mid'));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorCapture.Helper.capture_absent

end JsProof.Test262.DescriptorCapture.Helper
