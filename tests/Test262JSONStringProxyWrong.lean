import Test262JSONStringProxy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONStringProxy.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONStringProxy.lexAll s | none
  let c ← JSONStringProxy.parse ts
  return JSONStringProxy.check c

theorem wrong_descriptor : checked r#"var inner=new Proxy({},{getOwnPropertyDescriptor:function(){return {value:3,writable:false,enumerable:true,configurable:true};},get:function(){return 9;},ownKeys:function(){return ["q"];},});var outer=new Proxy(inner,{});assert.sameValue(JSON.stringify(outer),"{\"q\":3}");"# = some false := by kernel_rfl
theorem wrong_input : checked r#"var x=new Proxy([42],{get:function(t,k){if(k==="length")return 3;return Number(k);},});var y=new Proxy(x,{});assert.sameValue(JSON.stringify(x),"[42]");"# = some false := by kernel_rfl
theorem traps_inactive : checked r#"var keys=new Proxy(["n","n"],{});assert.throws(TypeError,function(){JSON.stringify({p:1},keys);});"# = some false := by kernel_rfl
theorem wrong_order : checked r#"var inner=new Proxy({},{getOwnPropertyDescriptor:function(){return {value:3,writable:false,enumerable:true,configurable:true};},get:function(){return 9;},ownKeys:function(){return ["z","a"];},});var outer=new Proxy(inner,{});assert.sameValue(JSON.stringify(inner),"{\"a\":9,\"z\":9}");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONStringProxy.Wrong.wrong_descriptor
#print axioms JsProof.Test262.JSONStringProxy.Wrong.wrong_input
#print axioms JsProof.Test262.JSONStringProxy.Wrong.traps_inactive
#print axioms JsProof.Test262.JSONStringProxy.Wrong.wrong_order

end JsProof.Test262.JSONStringProxy.Wrong
