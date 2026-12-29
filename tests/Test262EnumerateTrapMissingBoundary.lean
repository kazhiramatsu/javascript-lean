import Test262EnumerateTrapMissing
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateTrapMissing.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := EnumerateTrapMissing.lexAll s | return false
  return (EnumerateTrapMissing.parse ts).isSome

theorem excluded_inherited : admitted r#"var prop='valueOf';var ks=[prop];var traps=allowProxyTraps({getOwnPropertyDescriptor:function(){},ownKeys:function(){return ks;}});var wrapped=new Proxy({},traps);var keys=Reflect.ownKeys(wrapped);assert.notSameValue(keys,ks);assert.sameValue(Array.isArray(keys),true);assert.sameValue(keys.length,ks.length);assert.sameValue(keys[0],ks[0]);var one=Object.getOwnPropertyDescriptor(wrapped,prop);assert.sameValue(one,undefined);var many=Object.getOwnPropertyDescriptors(wrapped);assert.sameValue(prop in many,false);"# = false := by kernel_rfl
theorem excluded_wrong_list : admitted r#"var prop='unlisted';var ks=[prop];var traps=allowProxyTraps({getOwnPropertyDescriptor:function(){},ownKeys:function(){return other;}});var wrapped=new Proxy({},traps);var keys=Reflect.ownKeys(wrapped);assert.notSameValue(keys,ks);assert.sameValue(Array.isArray(keys),true);assert.sameValue(keys.length,ks.length);assert.sameValue(keys[0],ks[0]);var one=Object.getOwnPropertyDescriptor(wrapped,prop);assert.sameValue(one,undefined);var many=Object.getOwnPropertyDescriptors(wrapped);assert.sameValue(prop in many,false);"# = false := by kernel_rfl
theorem excluded_wrong_handler : admitted r#"var prop='unlisted';var ks=[prop];var traps=allowProxyTraps({getOwnPropertyDescriptor:function(){},ownKeys:function(){return ks;}});var wrapped=new Proxy({},traps);var keys=Reflect.ownKeys(wrapped);assert.notSameValue(keys,ks);assert.sameValue(Array.isArray(keys),true);assert.sameValue(keys.length,ks.length);assert.sameValue(keys[0],ks[0]);var one=Object.getOwnPropertyDescriptor(wrapped,other);assert.sameValue(one,undefined);var many=Object.getOwnPropertyDescriptors(wrapped);assert.sameValue(prop in many,false);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var prop='unlisted';var ks=[prop];var traps=allowProxyTraps({getOwnPropertyDescriptor:function(){},ownKeys:function(){return ks;}});var wrapped=new Proxy({},traps);var keys=Reflect.ownKeys(wrapped);assert.notSameValue(keys,ks);assert.sameValue(Array.isArray(keys),true);assert.sameValue(keys.length,ks.length);assert.sameValue(keys[0],ks[0]);var keys=Object.getOwnPropertyDescriptor(wrapped,prop);assert.sameValue(keys,undefined);var many=Object.getOwnPropertyDescriptors(wrapped);assert.sameValue(prop in many,false);"# = false := by kernel_rfl
theorem excluded_wrong_index : admitted r#"var prop='unlisted';var ks=[prop];var traps=allowProxyTraps({getOwnPropertyDescriptor:function(){},ownKeys:function(){return ks;}});var wrapped=new Proxy({},traps);var keys=Reflect.ownKeys(wrapped);assert.notSameValue(keys,ks);assert.sameValue(Array.isArray(keys),true);assert.sameValue(keys.length,ks.length);assert.sameValue(keys[0],ks[1]);var one=Object.getOwnPropertyDescriptor(wrapped,prop);assert.sameValue(one,undefined);var many=Object.getOwnPropertyDescriptors(wrapped);assert.sameValue(prop in many,false);"# = false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateTrapMissing.Boundary.excluded_inherited
#print axioms JsProof.Test262.EnumerateTrapMissing.Boundary.excluded_wrong_list
#print axioms JsProof.Test262.EnumerateTrapMissing.Boundary.excluded_wrong_handler
#print axioms JsProof.Test262.EnumerateTrapMissing.Boundary.excluded_shadow
#print axioms JsProof.Test262.EnumerateTrapMissing.Boundary.excluded_wrong_index

end JsProof.Test262.EnumerateTrapMissing.Boundary
