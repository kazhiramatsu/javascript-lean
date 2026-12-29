import Test262IteratorFlatDelegate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorFlatDelegate.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorFlatDelegate.lexAll s | return false
  return (IteratorFlatDelegate.parse ts).isSome

theorem excluded_yield_line : admitted r#"const g=[8].values().flatMap(function*(n){yield
n;yield* [n+1];});for(const v of [8,9]){const got=g.next();assert.sameValue(got.value,v);assert.sameValue(got.done,false);}const got=g.next();assert.sameValue(got.value,undefined);assert.sameValue(got.done,true);"# = false := by kernel_rfl
theorem excluded_star_line : admitted "const g=[8].values().flatMap(function*(n){yield n;yield\r\n* [n+1];});for(const v of [8,9]){const got=g.next();assert.sameValue(got.value,v);assert.sameValue(got.done,false);}const got=g.next();assert.sameValue(got.value,undefined);assert.sameValue(got.done,true);" = false := by kernel_rfl
theorem excluded_wrong_param : admitted r#"const g=[8].values().flatMap(function*(n){yield n;yield* [x+1];});for(const v of [8,9]){const got=g.next();assert.sameValue(got.value,v);assert.sameValue(got.done,false);}const got=g.next();assert.sameValue(got.value,undefined);assert.sameValue(got.done,true);"# = false := by kernel_rfl
theorem excluded_wrong_first : admitted r#"const g=[8].values().flatMap(function*(n){yield x;yield* [n+1];});for(const v of [8,9]){const got=g.next();assert.sameValue(got.value,v);assert.sameValue(got.done,false);}const got=g.next();assert.sameValue(got.value,undefined);assert.sameValue(got.done,true);"# = false := by kernel_rfl
theorem excluded_wrong_binding : admitted r#"const g=[8].values().flatMap(function*(n){yield n;yield* [n+1];});for(const v of [8,9]){const got=g.next();assert.sameValue(got.value,n);assert.sameValue(got.done,false);}const got=g.next();assert.sameValue(got.value,undefined);assert.sameValue(got.done,true);"# = false := by kernel_rfl
theorem excluded_shadow_iterator : admitted r#"const g=[8].values().flatMap(function*(n){yield n;yield* [n+1];});for(const g of [8,9]){const got=g.next();assert.sameValue(got.value,v);assert.sameValue(got.done,false);}const got=g.next();assert.sameValue(got.value,undefined);assert.sameValue(got.done,true);"# = false := by kernel_rfl
theorem excluded_no_delegation : admitted r#"const g=[8].values().flatMap(function*(n){yield n;yield [n+1];});for(const v of [8,9]){const got=g.next();assert.sameValue(got.value,v);assert.sameValue(got.done,false);}const got=g.next();assert.sameValue(got.value,undefined);assert.sameValue(got.done,true);"# = false := by kernel_rfl
theorem excluded_misbound : admitted r#"const g=[8].values().flatMap(function*(n){yield n;yield* [n+1];});for(const v of [8,9]){const got=other.next();assert.sameValue(got.value,v);assert.sameValue(got.done,false);}const got=g.next();assert.sameValue(got.value,undefined);assert.sameValue(got.done,true);"# = false := by kernel_rfl
theorem excluded_dynamic : admitted r#"const g=[8].values().flatMap(function*(n){yield n;yield* [n+f()];});for(const v of [8,9]){const got=g.next();assert.sameValue(got.value,v);assert.sameValue(got.done,false);}const got=g.next();assert.sameValue(got.value,undefined);assert.sameValue(got.done,true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorFlatDelegate.Boundary.excluded_yield_line
#print axioms JsProof.Test262.IteratorFlatDelegate.Boundary.excluded_star_line
#print axioms JsProof.Test262.IteratorFlatDelegate.Boundary.excluded_wrong_param
#print axioms JsProof.Test262.IteratorFlatDelegate.Boundary.excluded_wrong_first
#print axioms JsProof.Test262.IteratorFlatDelegate.Boundary.excluded_wrong_binding
#print axioms JsProof.Test262.IteratorFlatDelegate.Boundary.excluded_shadow_iterator
#print axioms JsProof.Test262.IteratorFlatDelegate.Boundary.excluded_no_delegation
#print axioms JsProof.Test262.IteratorFlatDelegate.Boundary.excluded_misbound
#print axioms JsProof.Test262.IteratorFlatDelegate.Boundary.excluded_dynamic

end JsProof.Test262.IteratorFlatDelegate.Boundary
