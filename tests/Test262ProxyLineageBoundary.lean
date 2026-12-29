import Test262ProxyLineage
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ProxyLineage.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ProxyLineage.lexAll s | return false
  return (ProxyLineage.parse ts).isSome

theorem excluded_implicit_asi : admitted r#"var witness={};var hooks=allowProxyTraps({getPrototypeOf:function(_input){return/*
*/witness;}});var p=new Proxy({},hooks);assert.sameValue(witness.isPrototypeOf(p),true);"# = false := by kernel_rfl
theorem excluded_uncaptured : admitted r#"var witness={};var hooks=allowProxyTraps({getPrototypeOf:function(_input){return absent;}});var p=new Proxy({},hooks);assert.sameValue(witness.isPrototypeOf(p),true);"# = false := by kernel_rfl
theorem excluded_method_swap : admitted r#"var witness={};var hooks=allowProxyTraps({setPrototypeOf:function(_input){return witness;}});var p=new Proxy({},hooks);assert.sameValue(witness.isPrototypeOf(p),true);"# = false := by kernel_rfl
theorem excluded_global_mask : admitted r#"var witness={};var Proxy=allowProxyTraps({getPrototypeOf:function(_input){return witness;}});var p=new Proxy({},Proxy);assert.sameValue(witness.isPrototypeOf(p),true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.ProxyLineage.Boundary.excluded_implicit_asi
#print axioms JsProof.Test262.ProxyLineage.Boundary.excluded_uncaptured
#print axioms JsProof.Test262.ProxyLineage.Boundary.excluded_method_swap
#print axioms JsProof.Test262.ProxyLineage.Boundary.excluded_global_mask

end JsProof.Test262.ProxyLineage.Boundary
