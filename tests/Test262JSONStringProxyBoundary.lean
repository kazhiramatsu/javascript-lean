import Test262JSONStringProxy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONStringProxy.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONStringProxy.lexAll s | return false
  return (JSONStringProxy.parse ts).isSome

theorem excluded_dynamic : admitted r#"var inner=new Proxy({},{getOwnPropertyDescriptor:function(){return {value:3,writable:false,enumerable:true,configurable:true};},get:function(){return this.z;},ownKeys:function(){return ["z","a"];},});var outer=new Proxy(inner,{});assert.sameValue(JSON.stringify({nest:outer}),"{\"nest\":{\"z\":9,\"a\":9}}");"# = false := by kernel_rfl
theorem excluded_computed_key : admitted r#"var inner=new Proxy({},{getOwnPropertyDescriptor:function(){return {value:3,writable:false,enumerable:true,configurable:true};},get:function(){return 9;},ownKeys:function(){return ["z","a"];},});var outer=new Proxy(inner,{});assert.sameValue(JSON.stringify({[outer]:outer}),"{\"nest\":{\"z\":9,\"a\":9}}");"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"var x=new Proxy([42],{get:function(t,k){if(k==="length")return 3;return Number(k);},});var y=new Proxy(earlier,{});assert.sameValue(JSON.stringify([y]),"[[0,1,2]]");"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var x=new Proxy([42],{get:function(Number,k){if(k==="length")return 3;return Number(k);},});var y=new Proxy(x,{});assert.sameValue(JSON.stringify([y]),"[[0,1,2]]");"# = false := by kernel_rfl
theorem excluded_line : admitted r#"var x=new Proxy([42],{get:function(t,k){if(k==="length")return
3;return Number(k);},});var y=new Proxy(x,{});assert.sameValue(JSON.stringify([y]),"[[0,1,2]]");"# = false := by kernel_rfl
theorem excluded_wrong_branch : admitted r#"var x=new Proxy([42],{get:function(t,k){if(t==="length")return 3;return Number(k);},});var y=new Proxy(x,{});assert.sameValue(JSON.stringify([y]),"[[0,1,2]]");"# = false := by kernel_rfl
theorem excluded_live : admitted r#"var box=Proxy.revocable({a:1},{});assert.throws(TypeError,function(){JSON.stringify([{v:box.proxy}]);});assert.throws(TypeError,function(){JSON.stringify(false,box.proxy);});"# = false := by kernel_rfl
theorem excluded_handle : admitted r#"var box=Proxy.revocable({a:1},{});box.revoke();assert.throws(TypeError,function(){JSON.stringify([{v:box}]);});assert.throws(TypeError,function(){JSON.stringify(false,box.proxy);});"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var box=Proxy.revocable({a:1},{});other.revoke();assert.throws(TypeError,function(){JSON.stringify([{v:box.proxy}]);});assert.throws(TypeError,function(){JSON.stringify(false,box.proxy);});"# = false := by kernel_rfl
theorem excluded_punctuation : admitted r#"var keys=new Proxy(["n","n"],{});assert.sameValue(JSON.stringify({<:9,m:4},keys),"{\"n\":9}");"# = false := by kernel_rfl
theorem excluded_effect : admitted r#"var inner=new Proxy({},{getOwnPropertyDescriptor:function(){return {value:3,writable:false,enumerable:true,configurable:true};},get:function(){inner.x=7;return 9;},ownKeys:function(){return ["z","z"];},});var outer=new Proxy(inner,{});assert.throws(TypeError,function(){JSON.stringify(inner);});"# = false := by kernel_rfl
theorem excluded_nested_trap : admitted r#"var inner=new Proxy({},{getOwnPropertyDescriptor:function(){return {value:3,writable:false,enumerable:true,configurable:true};},get:function(){return 9;},ownKeys:function(){return ["z","a"];},});var outer=new Proxy(inner,{get:function(a,b){if(b==='length') return 1;return Number(b);}});assert.sameValue(JSON.stringify({nest:outer}),"{\"nest\":{\"z\":9,\"a\":9}}");"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONStringProxy.Boundary.excluded_dynamic
#print axioms JsProof.Test262.JSONStringProxy.Boundary.excluded_computed_key
#print axioms JsProof.Test262.JSONStringProxy.Boundary.excluded_unknown
#print axioms JsProof.Test262.JSONStringProxy.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONStringProxy.Boundary.excluded_line
#print axioms JsProof.Test262.JSONStringProxy.Boundary.excluded_wrong_branch
#print axioms JsProof.Test262.JSONStringProxy.Boundary.excluded_live
#print axioms JsProof.Test262.JSONStringProxy.Boundary.excluded_handle
#print axioms JsProof.Test262.JSONStringProxy.Boundary.excluded_alias
#print axioms JsProof.Test262.JSONStringProxy.Boundary.excluded_punctuation
#print axioms JsProof.Test262.JSONStringProxy.Boundary.excluded_effect
#print axioms JsProof.Test262.JSONStringProxy.Boundary.excluded_nested_trap

end JsProof.Test262.JSONStringProxy.Boundary
