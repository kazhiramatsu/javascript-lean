import Test262EnumerateOwn
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateOwn.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := EnumerateOwn.lexAll s | none
  let c ← EnumerateOwn.parse ts
  return EnumerateOwn.check c

theorem inherited : checked r#"var P=function Local(){};P.prototype.keep={};var v=new P();v.keep={};var a=Object.entries(v);assert.sameValue(Array.isArray(a[0]),true);assert.sameValue(a[0][1],P.prototype.keep);"# = some false := by kernel_rfl
theorem visible : checked r#"var object={};Object.defineProperty(object,'dark',{value:{},enumerable:false,writable:true});var map=Object.getOwnPropertyDescriptors(object);assert.sameValue(!!map.dark,true);assert.sameValue(map.dark.value,object.dark,'identity’s value');assert.sameValue(Object.keys(map).length,0);"# = some false := by kernel_rfl
theorem leaked : checked r#"var C=function(){};C.prototype.extra={};var instanceValue=new C();var items=Object.values(instanceValue);assert.sameValue(items.length,1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateOwn.Wrong.inherited
#print axioms JsProof.Test262.EnumerateOwn.Wrong.visible
#print axioms JsProof.Test262.EnumerateOwn.Wrong.leaked

end JsProof.Test262.EnumerateOwn.Wrong
