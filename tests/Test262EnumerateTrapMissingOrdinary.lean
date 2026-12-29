import Test262EnumerateTrapMissing
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateTrapMissing.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := EnumerateTrapMissing.lexAll s | none
  let c ← EnumerateTrapMissing.parse ts
  return EnumerateTrapMissing.check c

theorem omitted : checked r#"var prop='unlisted';var ks=[prop];var traps=allowProxyTraps({getOwnPropertyDescriptor:function(){},ownKeys:function(){return ks;}});var wrapped=new Proxy({},traps);var keys=Reflect.ownKeys(wrapped);assert.notSameValue(keys,ks);assert.sameValue(Array.isArray(keys),true);assert.sameValue(keys.length,ks.length);assert.sameValue(keys[0],ks[0]);var one=Object.getOwnPropertyDescriptor(wrapped,prop);assert.sameValue(one,undefined);var many=Object.getOwnPropertyDescriptors(wrapped);assert.sameValue(prop in many,false);"# = some true := by kernel_rfl
theorem index : checked r#"var prop='12';var ks=[prop];var traps=allowProxyTraps({getOwnPropertyDescriptor:function(){},ownKeys:function(){return ks;}});var wrapped=new Proxy({},traps);var keys=Reflect.ownKeys(wrapped);assert.notSameValue(keys,ks);assert.sameValue(Array.isArray(keys),true);assert.sameValue(keys.length,ks.length);assert.sameValue(keys[0],ks[0]);var one=Object.getOwnPropertyDescriptor(wrapped,prop);assert.sameValue(one,undefined);var many=Object.getOwnPropertyDescriptors(wrapped);assert.sameValue(prop in many,false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.EnumerateTrapMissing.Ordinary.omitted
#print axioms JsProof.Test262.EnumerateTrapMissing.Ordinary.index

end JsProof.Test262.EnumerateTrapMissing.Ordinary
