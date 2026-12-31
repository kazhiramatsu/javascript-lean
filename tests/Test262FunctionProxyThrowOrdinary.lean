import Test262FunctionProxyThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionProxyThrow.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := FunctionProxyThrow.lexAll s | none
  let c ← FunctionProxyThrow.parse ts
  return FunctionProxyThrow.check c

theorem foreign_null : checked r#"var other=$262.createRealm().global;var handlers={get:function(){ handle.revoke(); return null; }}; var handle=other.Proxy.revocable(function(){},handlers);var f=handle.proxy; assert.sameValue(typeof f,'function'); assert.throws(TypeError,function(){new f();});"# = some true := by kernel_rfl
theorem local_null : checked r#"var handlers={get:function(){ handle.revoke(); return null; }}; var handle=Proxy.revocable(function(){},handlers);var f=handle.proxy; assert.sameValue(typeof f,'function'); assert.throws(TypeError,function(){new f();});"# = some true := by kernel_rfl
theorem fallthrough : checked r#"var handlers={get:function(){ handle.revoke(); /* no return */ }}; var handle=Proxy.revocable(function(){},handlers);var f=handle.proxy; assert.sameValue(typeof f,'function'); assert.throws(TypeError,function(){new f();});"# = some true := by kernel_rfl
theorem commented : checked r#"var other=$262.createRealm().global;var handlers={get:function(){ handle.revoke(); // trap done
 }}; var handle=other.Proxy.revocable(function(){},handlers);var f=handle.proxy; assert.sameValue(typeof f,'function'); assert.throws(TypeError,function(){new f();});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.FunctionProxyThrow.Ordinary.foreign_null
#print axioms JsProof.Test262.FunctionProxyThrow.Ordinary.local_null
#print axioms JsProof.Test262.FunctionProxyThrow.Ordinary.fallthrough
#print axioms JsProof.Test262.FunctionProxyThrow.Ordinary.commented

end JsProof.Test262.FunctionProxyThrow.Ordinary
