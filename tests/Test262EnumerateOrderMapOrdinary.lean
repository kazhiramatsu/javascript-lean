import Test262EnumerateOrderMap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateOrderMap.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := EnumerateOrderMap.lexAll s | none
  let c ← EnumerateOrderMap.parse ts
  return EnumerateOrderMap.check c

theorem distinct : checked r#"var d={};var first=Symbol('x');var next=Symbol('x');d[first]=1;d[next]=3;Object.defineProperty(d,first,{enumerable:false});var r=Object.getOwnPropertyDescriptors(d);assert.compareArray(Reflect.ownKeys(r),[first,next]);"# = some true := by kernel_rfl
theorem pattern : checked r#"var p=/(?:)/i;p.z=7;Object.defineProperty(p,'lastIndex',{writable:false});var view=Object.getOwnPropertyDescriptors(p);assert.compareArray(Reflect.ownKeys(view),['lastIndex','z']);"# = some true := by kernel_rfl
theorem indices : checked r#"var data={};data.z=7;data['20']=4;data['2']=3;Object.defineProperty(data,'z',{value:0});var names=Object.getOwnPropertyDescriptors(data);assert.compareArray(Reflect.ownKeys(names),['2','20','z']);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.EnumerateOrderMap.Ordinary.distinct
#print axioms JsProof.Test262.EnumerateOrderMap.Ordinary.pattern
#print axioms JsProof.Test262.EnumerateOrderMap.Ordinary.indices

end JsProof.Test262.EnumerateOrderMap.Ordinary
