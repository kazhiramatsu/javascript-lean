import Test262JSONStringProxy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONStringProxy.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONStringProxy.lexAll s | none
  let c ← JSONStringProxy.parse ts
  return JSONStringProxy.check c

theorem trap_chain : checked r#"var inner=new Proxy({},{getOwnPropertyDescriptor:function(){return {value:3,writable:false,enumerable:true,configurable:true};},get:function(){return 9;},ownKeys:function(){return ["z","a"];},});var outer=new Proxy(inner,{});assert.sameValue(JSON.stringify({nest:outer}),"{\"nest\":{\"z\":9,\"a\":9}}");"# = some true := by kernel_rfl
theorem index_chain : checked r#"var x=new Proxy([42],{get:function(t,k){if(k==="length")return 3;return Number(k);},});var y=new Proxy(x,{});assert.sameValue(JSON.stringify([y]),"[[0,1,2]]");"# = some true := by kernel_rfl
theorem list : checked r#"var keys=new Proxy(["n","n"],{});assert.sameValue(JSON.stringify({n:9,m:4},keys),"{\"n\":9}");"# = some true := by kernel_rfl
theorem hidden : checked r#"var inner=new Proxy({},{getOwnPropertyDescriptor:function(){return {value:3,writable:false,enumerable:false,configurable:true};},get:function(){return 9;},ownKeys:function(){return ["z"];},});var outer=new Proxy(inner,{});assert.sameValue(JSON.stringify(inner),"{}");"# = some true := by kernel_rfl
theorem bad_report : checked r#"var inner=new Proxy({},{getOwnPropertyDescriptor:function(){return {value:3,writable:false,enumerable:true,configurable:false};},get:function(){return 9;},ownKeys:function(){return ["z"];},});var outer=new Proxy(inner,{});assert.throws(TypeError,function(){JSON.stringify(outer);});"# = some true := by kernel_rfl
theorem duplicate : checked r#"var inner=new Proxy({},{getOwnPropertyDescriptor:function(){return {value:3,writable:false,enumerable:true,configurable:true};},get:function(){return 9;},ownKeys:function(){return ["z","z"];},});var outer=new Proxy(inner,{});assert.throws(TypeError,function(){JSON.stringify(inner);});"# = some true := by kernel_rfl
theorem revoked_handle : checked r#"var box=Proxy.revocable({a:1},{});box.revoke();assert.throws(TypeError,function(){JSON.stringify([{v:box.proxy}]);});assert.throws(TypeError,function(){JSON.stringify(false,box.proxy);});"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONStringProxy.Ordinary.trap_chain
#print axioms JsProof.Test262.JSONStringProxy.Ordinary.index_chain
#print axioms JsProof.Test262.JSONStringProxy.Ordinary.list
#print axioms JsProof.Test262.JSONStringProxy.Ordinary.hidden
#print axioms JsProof.Test262.JSONStringProxy.Ordinary.bad_report
#print axioms JsProof.Test262.JSONStringProxy.Ordinary.duplicate
#print axioms JsProof.Test262.JSONStringProxy.Ordinary.revoked_handle

end JsProof.Test262.JSONStringProxy.Ordinary
