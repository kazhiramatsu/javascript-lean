import Test262EnumerateTrapMissing
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateTrapMissing.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := EnumerateTrapMissing.lexAll s | none
  let c ← EnumerateTrapMissing.parse ts
  return EnumerateTrapMissing.check c

theorem leak : checked r#"var prop='unlisted';var ks=[prop];var traps=allowProxyTraps({getOwnPropertyDescriptor:function(){},ownKeys:function(){return ks;}});var wrapped=new Proxy({},traps);var keys=Reflect.ownKeys(wrapped);assert.notSameValue(keys,ks);assert.sameValue(Array.isArray(keys),true);assert.sameValue(keys.length,ks.length);assert.sameValue(keys[0],ks[0]);var one=Object.getOwnPropertyDescriptor(wrapped,prop);assert.sameValue(one,undefined);var many=Object.getOwnPropertyDescriptors(wrapped);assert.sameValue(prop in many,true);"# = some false := by kernel_rfl
theorem identity : checked r#"var prop='unlisted';var ks=[prop];var traps=allowProxyTraps({getOwnPropertyDescriptor:function(){},ownKeys:function(){return ks;}});var wrapped=new Proxy({},traps);var keys=Reflect.ownKeys(wrapped);assert.sameValue(keys,ks);assert.sameValue(Array.isArray(keys),true);assert.sameValue(keys.length,ks.length);assert.sameValue(keys[0],ks[0]);var one=Object.getOwnPropertyDescriptor(wrapped,prop);assert.sameValue(one,undefined);var many=Object.getOwnPropertyDescriptors(wrapped);assert.sameValue(prop in many,false);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateTrapMissing.Wrong.leak
#print axioms JsProof.Test262.EnumerateTrapMissing.Wrong.identity

end JsProof.Test262.EnumerateTrapMissing.Wrong
