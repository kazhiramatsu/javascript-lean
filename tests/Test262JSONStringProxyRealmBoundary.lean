import Test262JSONStringProxyRealm
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONStringProxyRealm.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONStringProxyRealm.lexAll s | return false
  return (JSONStringProxyRealm.parse ts).isSome

theorem excluded_unknown_global : admitted r#"var sibling=$262.createRealm().global;var Wrap=elsewhere.Proxy;var item=Wrap.revocable([1],{});item.revoke();assert.throws(TypeError,function(){JSON.stringify(5,item.proxy);});"# = false := by kernel_rfl
theorem excluded_wrong_constructor : admitted r#"var Factory=$262.createRealm().global.Proxy;var h=Proxy.revocable({a:3},{});h.revoke();assert.throws(TypeError,function(){JSON.stringify(["ok"],h.proxy);});"# = false := by kernel_rfl
theorem excluded_wrong_handle : admitted r#"var Factory=$262.createRealm().global.Proxy;var h=Factory.revocable({a:3},{});h.revoke();assert.throws(TypeError,function(){JSON.stringify(["ok"],h);});"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var JSON=$262.createRealm().global.Proxy;var h=JSON.revocable({a:3},{});h.revoke();assert.throws(TypeError,function(){JSON.stringify(["ok"],h.proxy);});"# = false := by kernel_rfl
theorem excluded_missing : admitted r#"var Factory=$262.createRealm().global.Proxy;var h=Factory.revocable({a:3},{});assert.throws(TypeError,function(){JSON.stringify(["ok"],h.proxy);});"# = false := by kernel_rfl
theorem excluded_parameter : admitted r#"var Factory=$262.createRealm().global.Proxy;var h=new Factory({a:3},{});h.revoke();assert.throws(TypeError,function(){JSON.stringify(["ok"],h.proxy);});"# = false := by kernel_rfl
theorem excluded_same_realm : admitted r#"var Factory=Proxy;var h=Factory.revocable({a:3},{});h.revoke();assert.throws(TypeError,function(){JSON.stringify(["ok"],h.proxy);});"# = false := by kernel_rfl
theorem excluded_dynamic : admitted r#"var Factory=$262.createRealm().global.Proxy;var h=Factory.revocable({a:3},{});h.revoke();assert.throws(TypeError,function(){JSON.stringify(unknown(),h.proxy);});"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONStringProxyRealm.Boundary.excluded_unknown_global
#print axioms JsProof.Test262.JSONStringProxyRealm.Boundary.excluded_wrong_constructor
#print axioms JsProof.Test262.JSONStringProxyRealm.Boundary.excluded_wrong_handle
#print axioms JsProof.Test262.JSONStringProxyRealm.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONStringProxyRealm.Boundary.excluded_missing
#print axioms JsProof.Test262.JSONStringProxyRealm.Boundary.excluded_parameter
#print axioms JsProof.Test262.JSONStringProxyRealm.Boundary.excluded_same_realm
#print axioms JsProof.Test262.JSONStringProxyRealm.Boundary.excluded_dynamic

end JsProof.Test262.JSONStringProxyRealm.Boundary
