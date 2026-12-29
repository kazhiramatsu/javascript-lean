import Test262JSONStringProxyRealm
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONStringProxyRealm.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONStringProxyRealm.lexAll s | none
  let c ← JSONStringProxyRealm.parse ts
  return JSONStringProxyRealm.check c

theorem current_ctor : checked r#"var sibling=$262.createRealm().global;var Wrap=sibling.Proxy;var item=Wrap.revocable([1],{});item.revoke();assert.throws(TypeError,function(){JSON.stringify(5,item.proxy);});"# = some true := by kernel_rfl
theorem direct_ctor : checked r#"var Factory=$262.createRealm().global.Proxy;var h=Factory.revocable({a:3},{});h.revoke();assert.throws(TypeError,function(){JSON.stringify(["ok"],h.proxy);});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONStringProxyRealm.Ordinary.current_ctor
#print axioms JsProof.Test262.JSONStringProxyRealm.Ordinary.direct_ctor

end JsProof.Test262.JSONStringProxyRealm.Ordinary
