import Test262IteratorArrayResult
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorArrayResult.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorArrayResult.lexAll s | none
  let c ← IteratorArrayResult.parse ts
  return IteratorArrayResult.check c

theorem suffix : checked r#"const stream=[5,7].values();assert.sameValue(Array.isArray(stream),false);const copied=stream.toArray();assert.sameValue(Array.isArray(copied),true);assert.sameValue(copied.length,2);const wanted=[5,7,2];for (const step of copied){const take=wanted.shift();assert.sameValue(step,take);}"# = some true := by kernel_rfl
theorem no_loop : checked r#"const stream=[8].values();const copied=stream.toArray();assert.sameValue(Array.isArray(copied),true);assert.sameValue(copied.length,1);"# = some true := by kernel_rfl
theorem quiet : checked r#"const stream=[].values();assert.sameValue(Array.isArray(stream),false);const copied=stream.toArray();assert.sameValue(Array.isArray(copied),true);assert.sameValue(copied.length,0);const wanted=[];for (const step of copied){const take=wanted.shift();assert.sameValue(step,take);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorArrayResult.Ordinary.suffix
#print axioms JsProof.Test262.IteratorArrayResult.Ordinary.no_loop
#print axioms JsProof.Test262.IteratorArrayResult.Ordinary.quiet

end JsProof.Test262.IteratorArrayResult.Ordinary
