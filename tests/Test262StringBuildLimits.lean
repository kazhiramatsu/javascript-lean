import Test262StringBuild
import Test262Reflexivity

/-! These inputs are parsed. Exceeding capacity produces no execution.
In particular a RangeError assertion cannot discharge an unavailable
allocation. No actual JavaScript process performs the huge operations. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

namespace JsProof.Test262.StringBuild.Limits

private def outcome (s : String) : Option (Option Report) := do
  let .ok ts := lexAll s | none
  let [.invoke app _] ← parse ts | none
  return app.run StringScripts.initial

theorem huge_repeat : outcome
    "assert.throws(RangeError,function(){'z'.repeat(5000000000);});" = some none := by kernel_rfl

theorem infinite_padding : outcome
    "assert.throws(RangeError,function(){'x'.padEnd(Infinity,'y');});" = some none := by kernel_rfl

theorem large_product : outcome
    "assert.sameValue('ab'.repeat(2500),'d');" = some none := by kernel_rfl

end JsProof.Test262.StringBuild.Limits

#print axioms JsProof.Test262.StringBuild.Limits.huge_repeat
#print axioms JsProof.Test262.StringBuild.Limits.infinite_padding
#print axioms JsProof.Test262.StringBuild.Limits.large_product
