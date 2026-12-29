import Test262EnumerateTrapMap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateTrapMap.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := EnumerateTrapMap.lexAll s | none
  let c ← EnumerateTrapMap.parse ts
  return EnumerateTrapMap.check c

theorem reversed : checked r#"var events='*';var base={p:4,q:7};var outerHandler=allowProxyTraps({getOwnPropertyDescriptor:function(o,x){assert.sameValue(o,base);events+='.'+x;return Object.getOwnPropertyDescriptor(o,x);},ownKeys:function(o){assert.sameValue(o,base);events+='!';return Object.getOwnPropertyNames(o);}});var innerHandler=allowProxyTraps({get:function(o,x,r){assert(x in o,'absent '+x);return o[x];}});var wrapped=new Proxy(base,new Proxy(outerHandler,innerHandler));var out=Object.getOwnPropertyDescriptors(wrapped);assert.sameValue(events,'*!.q.p');"# = some false := by kernel_rfl
theorem missing_snapshot : checked r#"var events='*';var base={};var outerHandler=allowProxyTraps({getOwnPropertyDescriptor:function(o,x){assert.sameValue(o,base);events+='.'+x;return Object.getOwnPropertyDescriptor(o,x);},ownKeys:function(o){assert.sameValue(o,base);events+='!';return Object.getOwnPropertyNames(o);}});var innerHandler=allowProxyTraps({get:function(o,x,r){assert(x in o,'absent '+x);return o[x];}});var wrapped=new Proxy(base,new Proxy(outerHandler,innerHandler));var out=Object.getOwnPropertyDescriptors(wrapped);assert.sameValue(events,'*');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateTrapMap.Wrong.reversed
#print axioms JsProof.Test262.EnumerateTrapMap.Wrong.missing_snapshot

end JsProof.Test262.EnumerateTrapMap.Wrong
