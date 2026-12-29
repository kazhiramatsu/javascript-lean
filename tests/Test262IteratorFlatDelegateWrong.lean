import Test262IteratorFlatDelegate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorFlatDelegate.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorFlatDelegate.lexAll s | none
  let c ← IteratorFlatDelegate.parse ts
  return IteratorFlatDelegate.check c

theorem short : checked r#"const g=[8].values().flatMap(function*(n){yield n;yield* [n+1];});for(const v of [8]){const got=g.next();assert.sameValue(got.value,v);assert.sameValue(got.done,false);}const got=g.next();assert.sameValue(got.value,undefined);assert.sameValue(got.done,true);"# = some false := by kernel_rfl
theorem continued : checked r#"const g=[2,3].values().flatMap(function*(n){yield n;yield* [];});for(const v of [2,3]){const got=g.next();assert.sameValue(got.value,v);assert.sameValue(got.done,false);}const got=g.next();assert.sameValue(got.value,undefined);assert.sameValue(got.done,false);"# = some false := by kernel_rfl
theorem swapped : checked r#"const g=[8].values().flatMap(function*(n){yield n;yield* [n+1];});for(const v of [9,8]){const got=g.next();assert.sameValue(got.value,v);assert.sameValue(got.done,false);}const got=g.next();assert.sameValue(got.value,undefined);assert.sameValue(got.done,true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.IteratorFlatDelegate.Wrong.short
#print axioms JsProof.Test262.IteratorFlatDelegate.Wrong.continued
#print axioms JsProof.Test262.IteratorFlatDelegate.Wrong.swapped

end JsProof.Test262.IteratorFlatDelegate.Wrong
