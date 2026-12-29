import Test262IteratorArrayResult
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorArrayResult.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorArrayResult.lexAll s | none
  let c ← IteratorArrayResult.parse ts
  return IteratorArrayResult.check c

theorem second : checked r#"const stream=[4,8].values();assert.sameValue(Array.isArray(stream),false);const copied=stream.toArray();assert.sameValue(Array.isArray(copied),true);assert.sameValue(copied.length,2);const wanted=[4,2];for (const step of copied){const take=wanted.shift();assert.sameValue(step,take);}"# = some false := by kernel_rfl
theorem missing : checked r#"const stream=[2].values();const copied=stream.toArray();assert.sameValue(Array.isArray(copied),true);assert.sameValue(copied.length,1);const wanted=[];for (const step of copied){const take=wanted.shift();assert.sameValue(step,take);}"# = some false := by kernel_rfl
theorem iterator : checked r#"const stream=[4].values();assert.sameValue(Array.isArray(stream),true);const copied=stream.toArray();assert.sameValue(Array.isArray(copied),true);assert.sameValue(copied.length,1);"# = some false := by kernel_rfl
theorem result : checked r#"const stream=[0].values();const copied=stream.toArray();assert.sameValue(Array.isArray(copied),false);assert.sameValue(copied.length,1);"# = some false := by kernel_rfl
theorem length : checked r#"const stream=[1,3].values();const copied=stream.toArray();assert.sameValue(Array.isArray(copied),true);assert.sameValue(copied.length,1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorArrayResult.Wrong.second
#print axioms JsProof.Test262.IteratorArrayResult.Wrong.missing
#print axioms JsProof.Test262.IteratorArrayResult.Wrong.iterator
#print axioms JsProof.Test262.IteratorArrayResult.Wrong.result
#print axioms JsProof.Test262.IteratorArrayResult.Wrong.length

end JsProof.Test262.IteratorArrayResult.Wrong
