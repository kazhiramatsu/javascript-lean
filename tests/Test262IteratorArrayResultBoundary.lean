import Test262IteratorArrayResult
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorArrayResult.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorArrayResult.lexAll s | return false
  return (IteratorArrayResult.parse ts).isSome

theorem excluded_out : admitted r#"const stream=[5,7].values();assert.sameValue(Array.isArray(stream),false);const copied=stream.toArray();assert.sameValue(Array.isArray(copied),true);assert.sameValue(copied.length,2);const wanted=[5,7,2];for (const step of stream){const take=wanted.shift();assert.sameValue(step,take);}"# = false := by kernel_rfl
theorem excluded_self : admitted r#"const stream=[5,7].values();assert.sameValue(Array.isArray(stream),false);const copied=stream.toArray();assert.sameValue(Array.isArray(copied),true);assert.sameValue(copied.length,2);const wanted=[5,7,2];for (const step of copied){const take=copied.shift();assert.sameValue(step,take);}"# = false := by kernel_rfl
theorem excluded_mask : admitted r#"const stream=[5,7].values();assert.sameValue(Array.isArray(stream),false);const copied=stream.toArray();assert.sameValue(Array.isArray(copied),true);assert.sameValue(copied.length,2);const wanted=[5,7,2];for (const step of copied){const assert=wanted.shift();assert.sameValue(step,take);}"# = false := by kernel_rfl
theorem excluded_mutate : admitted r#"const stream=[5,7].values();assert.sameValue(Array.isArray(stream),false);const copied=stream.toArray();assert.sameValue(Array.isArray(copied),true);assert.sameValue(copied.length,2);const wanted=[5,7,2];for (const step of copied){const take=wanted.pop();assert.sameValue(step,take);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorArrayResult.Boundary.excluded_out
#print axioms JsProof.Test262.IteratorArrayResult.Boundary.excluded_self
#print axioms JsProof.Test262.IteratorArrayResult.Boundary.excluded_mask
#print axioms JsProof.Test262.IteratorArrayResult.Boundary.excluded_mutate

end JsProof.Test262.IteratorArrayResult.Boundary
