import Test262FunctionProxyThrow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionProxyThrow.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FunctionProxyThrow.lexAll s | return false
  return (FunctionProxyThrow.parse ts).isSome

theorem excluded_ordinary : admitted r#"var other=$262.createRealm().global;var handlers={get:function(){ handle.revoke(); return null; }}; var handle=Proxy.revocable(function(){},handlers);var f=handle.proxy; assert.sameValue(typeof f,'function'); assert.throws(TypeError,function(){new f();});"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"var handlers={get:function(){ handle.revoke(); return null; }}; var handle=Proxy.revocable(function(){},handlers);var f=handle.proxy; assert.sameValue(typeof f,'function'); assert.throws(other.TypeError,function(){new f();});"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var other=$262.createRealm().global;var handlers={get:function(){ handle.revoke(); handle.revoke();return null; }}; var handle=other.Proxy.revocable(function(){},handlers);var f=handle.proxy; assert.sameValue(typeof f,'function'); assert.throws(TypeError,function(){new f();});"# = false := by kernel_rfl
theorem excluded_name : admitted r#"var other=$262.createRealm().global;var handlers={set:function(){ handle.revoke(); return null; }}; var handle=other.Proxy.revocable(function(){},handlers);var f=handle.proxy; assert.sameValue(typeof f,'function'); assert.throws(TypeError,function(){new f();});"# = false := by kernel_rfl
theorem excluded_target : admitted r#"var handlers={get:function(){ handle.revoke(); return null; }}; var handle=Proxy.revocable(()=>0,handlers);var f=handle.proxy; assert.sameValue(typeof f,'function'); assert.throws(TypeError,function(){new f();});"# = false := by kernel_rfl
theorem excluded_extra_body : admitted r#"var other=$262.createRealm().global;var handlers={get:function(){ handle.revoke(); return null; }}; var handle=other.Proxy.revocable(function(){return {};},handlers);var f=handle.proxy; assert.sameValue(typeof f,'function'); assert.throws(TypeError,function(){new f();});"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var handlers={get:function(){ handle.revoke(); return
null; }}; var handle=Proxy.revocable(function(){},handlers);var f=handle.proxy; assert.sameValue(typeof f,'function'); assert.throws(TypeError,function(){new f();});"# = false := by kernel_rfl
theorem excluded_comma : admitted r#"var handlers={get:function(){ handle.revoke(); /* no return */ }}; var handle=Proxy.revocable(function(){},handlers);var f=handle.proxy; assert.sameValue(typeof f,'function'); assert.throws(TypeError,function(){(new f(),0);});"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var other=$262.createRealm().global;var handlers={get:function(handle){ handle.revoke(); return null; }}; var handle=other.Proxy.revocable(function(){},handlers);var f=handle.proxy; assert.sameValue(typeof f,'function'); assert.throws(TypeError,function(){new f();});"# = false := by kernel_rfl
theorem excluded_proto : admitted r#"var handlers={get:function(){ handle.revoke(); return null; }}; var handle=Proxy.revocable(function(){},handlers);var f=handle.revoke; assert.sameValue(typeof f,'function'); assert.throws(TypeError,function(){new f();});"# = false := by kernel_rfl

#print axioms JsProof.Test262.FunctionProxyThrow.Boundary.excluded_ordinary
#print axioms JsProof.Test262.FunctionProxyThrow.Boundary.excluded_unbound
#print axioms JsProof.Test262.FunctionProxyThrow.Boundary.excluded_extra
#print axioms JsProof.Test262.FunctionProxyThrow.Boundary.excluded_name
#print axioms JsProof.Test262.FunctionProxyThrow.Boundary.excluded_target
#print axioms JsProof.Test262.FunctionProxyThrow.Boundary.excluded_extra_body
#print axioms JsProof.Test262.FunctionProxyThrow.Boundary.excluded_line
#print axioms JsProof.Test262.FunctionProxyThrow.Boundary.excluded_comma
#print axioms JsProof.Test262.FunctionProxyThrow.Boundary.excluded_shadow
#print axioms JsProof.Test262.FunctionProxyThrow.Boundary.excluded_proto

end JsProof.Test262.FunctionProxyThrow.Boundary
