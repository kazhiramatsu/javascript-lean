import Test262ProxyLineage
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ProxyLineage.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ProxyLineage.lexAll s | none
  let c ← ProxyLineage.parse ts
  return ProxyLineage.check c

theorem present : checked r#"var witness={};var hooks=allowProxyTraps({getPrototypeOf:function(_input){return witness;}});var p=new Proxy({},hooks);assert.sameValue(witness.isPrototypeOf(p),true);"# = some true := by kernel_rfl
theorem shadowed : checked r#"var witness=[];var hooks=allowProxyTraps({getPrototypeOf:function(witness){return witness;}});var p=new Proxy({},hooks);assert.sameValue(witness.isPrototypeOf(p),false);"# = some true := by kernel_rfl
theorem no_parent : checked r#"var witness={};var hooks=allowProxyTraps({getPrototypeOf:function(obj){return null;}});var p=new Proxy({},hooks);assert.sameValue(witness.isPrototypeOf(p),false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ProxyLineage.Ordinary.present
#print axioms JsProof.Test262.ProxyLineage.Ordinary.shadowed
#print axioms JsProof.Test262.ProxyLineage.Ordinary.no_parent

end JsProof.Test262.ProxyLineage.Ordinary
