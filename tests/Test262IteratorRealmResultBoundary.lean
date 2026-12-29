import Test262IteratorRealmResult
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorRealmResult.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := IteratorRealmResult.lexAll s | return false
  return (IteratorRealmResult.parse ts).isSome

theorem excluded_same_source : admitted r#"const foreign=$262.createRealm().global;const source=[8,5].values();assert.sameValue(source,Iterator.from(source));assert.sameValue(source!==other.Iterator.from(source),true);"# = false := by kernel_rfl
theorem excluded_mutation : admitted r#"const foreign=$262.createRealm().global;const bucket=[4].values().toArray();assert.sameValue(bucket instanceof Array,true);assert.sameValue(bucket instanceof foreign.Array,false);bucket=foreign.Iterator.prototype.toArray.call([7,2].values());assert.sameValue(bucket instanceof Array,false);assert.sameValue(bucket instanceof foreign.Array,true);"# = false := by kernel_rfl
theorem excluded_swapped : admitted r#"const foreign=$262.createRealm().global;let bucket=[4].values().toArray();assert.sameValue(bucket instanceof Array,true);assert.sameValue(bucket instanceof foreign.Array,false);bucket=foreign.Iterator.prototype.toArray.apply([7,2].values());assert.sameValue(bucket instanceof Array,false);assert.sameValue(bucket instanceof foreign.Array,true);"# = false := by kernel_rfl
theorem excluded_other : admitted r#"const foreign=$262.createRealm().global;let bucket=[4].values().toArray();assert.sameValue(bucket instanceof Array,true);assert.sameValue(bucket instanceof foreign.Array,false);different=foreign.Iterator.prototype.toArray.call([7,2].values());assert.sameValue(bucket instanceof Array,false);assert.sameValue(bucket instanceof foreign.Array,true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.IteratorRealmResult.Boundary.excluded_same_source
#print axioms JsProof.Test262.IteratorRealmResult.Boundary.excluded_mutation
#print axioms JsProof.Test262.IteratorRealmResult.Boundary.excluded_swapped
#print axioms JsProof.Test262.IteratorRealmResult.Boundary.excluded_other

end JsProof.Test262.IteratorRealmResult.Boundary
