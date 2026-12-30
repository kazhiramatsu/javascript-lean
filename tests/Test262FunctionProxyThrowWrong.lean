import Test262FunctionProxyThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionProxyThrow.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionProxyThrow.lexAll s | none
  let c ← FunctionProxyThrow.parse ts
  return FunctionProxyThrow.check c

theorem type : checked r#"var handlers={get:function(){ handle.revoke(); return null; }}; var handle=Proxy.revocable(function(){},handlers);var f=handle.proxy; assert.sameValue(typeof f,'object'); assert.throws(TypeError,function(){new f();});"# = some false := by kernel_rfl
theorem holder : checked r#"var other=$262.createRealm().global;var handlers={get:function(){ handle.revoke(); return handle; }}; var handle=other.Proxy.revocable(function(){},handlers);var f=handle.proxy; assert.sameValue(typeof f,'function'); assert.throws(TypeError,function(){new f();});"# = some false := by kernel_rfl
theorem realm : checked r#"var other=$262.createRealm().global;var handlers={get:function(){ handle.revoke(); return null; }}; var handle=other.Proxy.revocable(function(){},handlers);var f=handle.proxy; assert.sameValue(typeof f,'function'); assert.throws(other.TypeError,function(){new f();});"# = some false := by kernel_rfl
theorem kind : checked r#"var handlers={get:function(){ handle.revoke(); return null; }}; var handle=Proxy.revocable(function(){},handlers);var f=handle.proxy; assert.sameValue(typeof f,'function'); assert.throws(ReferenceError,function(){new f();});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.FunctionProxyThrow.Wrong.type
#print axioms JsProof.Test262.FunctionProxyThrow.Wrong.holder
#print axioms JsProof.Test262.FunctionProxyThrow.Wrong.realm
#print axioms JsProof.Test262.FunctionProxyThrow.Wrong.kind

end JsProof.Test262.FunctionProxyThrow.Wrong
