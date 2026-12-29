import Test262JSONStringProxyRealm
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONStringProxyRealm.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONStringProxyRealm.lexAll s | none
  let c ← JSONStringProxyRealm.parse ts
  return JSONStringProxyRealm.check c

theorem wrong_ctor : checked r#"var sibling=$262.createRealm().global;var Wrap=sibling.Proxy;var item=Wrap.revocable([1],{});item.revoke();assert.throws(sibling.TypeError,function(){JSON.stringify(5,item.proxy);});"# = some false := by kernel_rfl
theorem wrong_ctor_array : checked r#"var sibling=$262.createRealm().global;var Wrap=sibling.Proxy;var item=Wrap.revocable([1],{});item.revoke();assert.throws(sibling.TypeError,function(){JSON.stringify([[42]],item.proxy);});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONStringProxyRealm.Wrong.wrong_ctor
#print axioms JsProof.Test262.JSONStringProxyRealm.Wrong.wrong_ctor_array

end JsProof.Test262.JSONStringProxyRealm.Wrong
