import Test262HTMLDDAAsync
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.HTMLDDAAsync.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := HTMLDDAAsync.lexAll s | none
  let c ← HTMLDDAAsync.parse ts
  return HTMLDDAAsync.check c

theorem first_job : checked r#"async function examine(){var exotic=$262.IsHTMLDDA;var stream={[Symbol.asyncIterator]:exotic,get [Symbol.iterator](){throw new Test262Error("bad fallback");},};for await(var x of stream)return "unexpected";return "unreachable";}examine().then($DONE,function(reason){assert.sameValue(reason.constructor,TypeError,"caught "+":"+" "+reason);}).then($DONE,$DONE);"# = some true := by kernel_rfl
theorem continued : checked r#"async function examine(){var exotic=$262.IsHTMLDDA;var stream={[Symbol.asyncIterator]:exotic,get [Symbol.iterator](){throw new Test262Error("bad fallback");},};// probe
for await(var x of stream)return "unexpected";return "unreachable";}examine().then($DONE,function(reason){assert.sameValue(reason.constructor,TypeError,"𝒵 "+":"+" "+reason);}).then($DONE,$DONE);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.HTMLDDAAsync.Ordinary.first_job
#print axioms JsProof.Test262.HTMLDDAAsync.Ordinary.continued

end JsProof.Test262.HTMLDDAAsync.Ordinary
