import Test262ProxyLineage
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ProxyLineage.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ProxyLineage.lexAll s | none
  let c ← ProxyLineage.parse ts
  return ProxyLineage.check c

theorem lexical_not_global : checked r#"var witness={};var hooks=allowProxyTraps({getPrototypeOf:function(witness){return witness;}});var p=new Proxy({},hooks);assert.sameValue(witness.isPrototypeOf(p),true);"# = some false := by kernel_rfl
theorem null_hit : checked r#"var witness={};var hooks=allowProxyTraps({getPrototypeOf:function(q){return null;}});var p=new Proxy({},hooks);assert.sameValue(witness.isPrototypeOf(p),true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ProxyLineage.Wrong.lexical_not_global
#print axioms JsProof.Test262.ProxyLineage.Wrong.null_hit

end JsProof.Test262.ProxyLineage.Wrong
