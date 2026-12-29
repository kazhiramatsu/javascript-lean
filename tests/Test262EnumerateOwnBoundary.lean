import Test262EnumerateOwn
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateOwn.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := EnumerateOwn.lexAll s | return false
  return (EnumerateOwn.parse ts).isSome

theorem excluded_wrong_shape : admitted r#"var P=function Local(){};P.prototype.__proto__={};var v=new P();v.keep={};var a=Object.entries(v);assert.sameValue(Array.isArray(a[0]),true);assert.sameValue(a[0][1],v.keep);"# = false := by kernel_rfl
theorem excluded_effect : admitted r#"var object={};Object.defineProperty(object,'dark',{get:function(){return 7;},enumerable:false,writable:true});var map=Object.getOwnPropertyDescriptors(object);assert.sameValue(!!map.dark,true);assert.sameValue(map.dark.value,object.dark,'identity’s value');assert.sameValue(Object.keys(map).length,1);"# = false := by kernel_rfl
theorem excluded_not_literal : admitted r#"var C=function(){return null;};C.prototype.extra={};var instanceValue=new C();var items=Object.values(instanceValue);assert.sameValue(items.length,0);"# = false := by kernel_rfl
theorem excluded_wrong_call : admitted r#"var P=function Local(){};P.prototype.keep={};var v=new P();v.keep={};var a=Array.entries(v);assert.sameValue(Array.isArray(a[0]),true);assert.sameValue(a[0][1],v.keep);"# = false := by kernel_rfl
theorem excluded_star : admitted r#"var object={};Object.defineProperty(object,'dark',{value:{},enumerable:false,writable:true});var map=Object.getOwnPropertyDescriptors(object);assert.sameValue(!!map.dark,true);assert.sameValue(map.dark.value,object.dark,'identity’s value');assert.sameValue(Object.keys(map).length,1);;"# = false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateOwn.Boundary.excluded_wrong_shape
#print axioms JsProof.Test262.EnumerateOwn.Boundary.excluded_effect
#print axioms JsProof.Test262.EnumerateOwn.Boundary.excluded_not_literal
#print axioms JsProof.Test262.EnumerateOwn.Boundary.excluded_wrong_call
#print axioms JsProof.Test262.EnumerateOwn.Boundary.excluded_star

end JsProof.Test262.EnumerateOwn.Boundary
