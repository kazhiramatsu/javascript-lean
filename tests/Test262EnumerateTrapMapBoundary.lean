import Test262EnumerateTrapMap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateTrapMap.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := EnumerateTrapMap.lexAll s | return false
  return (EnumerateTrapMap.parse ts).isSome

theorem excluded_swapped : admitted r#"var events='*';var base={p:4,q:7};var outerHandler=allowProxyTraps({getOwnPropertyDescriptor:function(o,x){assert.sameValue(o,base);events+='.'+x;return Object.getOwnPropertyDescriptor(o,x);},ownKeys:function(o){assert.sameValue(o,base);events+='!';return Object.getOwnPropertyNames(o);}});var innerHandler=allowProxyTraps({get:function(o,x,r){assert(x in o,'absent '+x);return o[x];}});var wrapped=new Proxy(base,new Proxy(innerHandler,outerHandler));var out=Object.getOwnPropertyDescriptors(wrapped);assert.sameValue(events,'*!.p.q');"# = false := by kernel_rfl
theorem excluded_bad_alias : admitted r#"var events='*';var base={p:4,q:7};var outerHandler=allowProxyTraps({getOwnPropertyDescriptor:function(o,events){assert.sameValue(o,base);events+='.'+x;return Object.getOwnPropertyDescriptor(o,x);},ownKeys:function(o){assert.sameValue(o,base);events+='!';return Object.getOwnPropertyNames(o);}});var innerHandler=allowProxyTraps({get:function(o,x,r){assert(x in o,'absent '+x);return o[x];}});var wrapped=new Proxy(base,new Proxy(outerHandler,innerHandler));var out=Object.getOwnPropertyDescriptors(wrapped);assert.sameValue(events,'*!.p.q');"# = false := by kernel_rfl
theorem excluded_trap : admitted r#"var events='*';var base={p:4,q:7};var outerHandler=allowProxyTraps({getOwnPropertyDescriptor:function(o,x){assert.sameValue(o,base);events+='.'+x;return Object.getOwnPropertyDescriptor(o,x);},ownKeys:function(o){assert.sameValue(o,base);events+='!';return Object.getOwnPropertyNames(o);}});var innerHandler=allowProxyTraps({get:function(o,x,r){assert(x in o,'absent '+x);return 42;}});var wrapped=new Proxy(base,new Proxy(outerHandler,innerHandler));var out=Object.getOwnPropertyDescriptors(wrapped);assert.sameValue(events,'*!.p.q');"# = false := by kernel_rfl
theorem excluded_unrelated : admitted r#"var events='*';var base={p:4,q:7};var outerHandler=allowProxyTraps({getOwnPropertyDescriptor:function(o,x){assert.sameValue(o,base);events+='.'+x;return Object.getOwnPropertyDescriptor(o,x);},ownKeys:function(o){assert.sameValue(o,base);events+='!';return Object.getOwnPropertyNames(o);}});var innerHandler=allowProxyTraps({get:function(o,x,r){assert(x in o,'absent '+x);return o[x];}});var wrapped=new Proxy(base,new Proxy(outerHandler,innerHandler));var out=Object.getOwnPropertyDescriptors(base);assert.sameValue(events,'*!.p.q');"# = false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateTrapMap.Boundary.excluded_swapped
#print axioms JsProof.Test262.EnumerateTrapMap.Boundary.excluded_bad_alias
#print axioms JsProof.Test262.EnumerateTrapMap.Boundary.excluded_trap
#print axioms JsProof.Test262.EnumerateTrapMap.Boundary.excluded_unrelated

end JsProof.Test262.EnumerateTrapMap.Boundary
