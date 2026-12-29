import Test262DescriptorCallbacks
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorCallbacks.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorCallbacks.parse ts
  return DescriptorCallbacks.check m helper p

theorem wrong_sender : checked .both false r#"var a=4;var b=3;var cell={};var send=function(u,v){a=u;b=v;};Object.defineProperty(cell,"x",{set:send});cell.x=41;var d=Object.getOwnPropertyDescriptor(cell,"x");assert.sameValue(d.set,send);assert.sameValue(a,3);assert.sameValue(typeof b,"undefined");"# = some false := by kernel_rfl
theorem second_actual : checked .both false r#"var a=4;var b=3;var cell={};var send=function(u,v){a=u;b=v;};Object.defineProperty(cell,"x",{set:send});cell.x=41;var d=Object.getOwnPropertyDescriptor(cell,"x");assert.sameValue(d.set,send);assert.sameValue(a,41);assert.sameValue(typeof b,"number");"# = some false := by kernel_rfl
theorem other_receiver : checked .both false r#"var called=false;var o={n:1};var recv=function(p,q){called=true;return this;};Object.defineProperty(o,"s",{get:recv});assert(o.hasOwnProperty("s"));assert.sameValue(o.s,called);assert(called);"# = some false := by kernel_rfl
theorem silent_get : checked .both false r#"var v=false;var p={};Object.defineProperty(p,"q",{get:function(){v=true;}});assert.sameValue(typeof p.q,"undefined");assert.sameValue(v,false);"# = some false := by kernel_rfl
theorem stale_index : checked .both false r#"var box=(function(k){return arguments;}(7));var touched=false;Object.defineProperties(box,{"0":{get:function(){touched=true;return 91;}}});assert.sameValue(box[0],7);assert(touched);"# = some false := by kernel_rfl
theorem outer_param : checked .both false r#"var k=7;var a={};Object.defineProperty(a,"v",{get:function(k){return k;}});assert.sameValue(typeof a.v,"number");assert.sameValue(k,7);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorCallbacks.Wrong.wrong_sender
#print axioms JsProof.Test262.DescriptorCallbacks.Wrong.second_actual
#print axioms JsProof.Test262.DescriptorCallbacks.Wrong.other_receiver
#print axioms JsProof.Test262.DescriptorCallbacks.Wrong.silent_get
#print axioms JsProof.Test262.DescriptorCallbacks.Wrong.stale_index
#print axioms JsProof.Test262.DescriptorCallbacks.Wrong.outer_param
end JsProof.Test262.DescriptorCallbacks.Wrong
