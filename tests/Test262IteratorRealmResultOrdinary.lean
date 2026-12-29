import Test262IteratorRealmResult
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.IteratorRealmResult.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := IteratorRealmResult.lexAll s | none
  let c ← IteratorRealmResult.parse ts
  return IteratorRealmResult.check c

theorem rewrapped : checked r#"const foreign=$262.createRealm().global;const source=[8,5].values();assert.sameValue(source,Iterator.from(source));assert.sameValue(source!==foreign.Iterator.from(source),true);"# = some true := by kernel_rfl
theorem owner : checked r#"const foreign=$262.createRealm().global;let bucket=[4].values().toArray();assert.sameValue(bucket instanceof Array,true);assert.sameValue(bucket instanceof foreign.Array,false);bucket=foreign.Iterator.prototype.toArray.call([7,2].values());assert.sameValue(bucket instanceof Array,false);assert.sameValue(bucket instanceof foreign.Array,true);"# = some true := by kernel_rfl
theorem empty_pair : checked r#"const foreign=$262.createRealm().global;let bucket=[].values().toArray();assert.sameValue(bucket instanceof Array,true);assert.sameValue(bucket instanceof foreign.Array,false);bucket=foreign.Iterator.prototype.toArray.call([].values());assert.sameValue(bucket instanceof Array,false);assert.sameValue(bucket instanceof foreign.Array,true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.IteratorRealmResult.Ordinary.rewrapped
#print axioms JsProof.Test262.IteratorRealmResult.Ordinary.owner
#print axioms JsProof.Test262.IteratorRealmResult.Ordinary.empty_pair

end JsProof.Test262.IteratorRealmResult.Ordinary
