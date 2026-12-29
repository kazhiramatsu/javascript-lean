import Test262IteratorFlatDelegate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorFlatDelegate.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorFlatDelegate.lexAll s | none
  let c ← IteratorFlatDelegate.parse ts
  return IteratorFlatDelegate.check c

theorem ordered : checked r#"const g=[9,4].values().flatMap(function*(n){yield n;yield* [n+2,n+1];});for(const v of [9,11,10,4,6,5]){const got=g.next();assert.sameValue(got.value,v);assert.sameValue(got.done,false);}const got=g.next();assert.sameValue(got.value,undefined);assert.sameValue(got.done,true);"# = some true := by kernel_rfl
theorem empty_literal : checked r#"const g=[2,3].values().flatMap(function*(n){yield n;yield* [];});for(const v of [2,3]){const got=g.next();assert.sameValue(got.value,v);assert.sameValue(got.done,false);}const got=g.next();assert.sameValue(got.value,undefined);assert.sameValue(got.done,true);"# = some true := by kernel_rfl
theorem single : checked r#"const g=[8].values().flatMap(function*(n){yield n;yield* [n+1];});for(const v of [8,9]){const got=g.next();assert.sameValue(got.value,v);assert.sameValue(got.done,false);}const got=g.next();assert.sameValue(got.value,undefined);assert.sameValue(got.done,true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorFlatDelegate.Ordinary.ordered
#print axioms JsProof.Test262.IteratorFlatDelegate.Ordinary.empty_literal
#print axioms JsProof.Test262.IteratorFlatDelegate.Ordinary.single

end JsProof.Test262.IteratorFlatDelegate.Ordinary
