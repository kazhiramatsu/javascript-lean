import Test262EnumerateOrderMap
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.EnumerateOrderMap.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := EnumerateOrderMap.lexAll s | return false
  return (EnumerateOrderMap.parse ts).isSome

theorem excluded_missing : admitted r#"var d={};var first=Symbol('x');var next=Symbol('x');d[first]=1;d[absent]=3;Object.defineProperty(d,first,{enumerable:false});var r=Object.getOwnPropertyDescriptors(d);assert.compareArray(Reflect.ownKeys(r),[first,next]);"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var d={};var first=Symbol('x');var first=Symbol('x');d[first]=1;d[next]=3;Object.defineProperty(d,first,{enumerable:false});var r=Object.getOwnPropertyDescriptors(d);assert.compareArray(Reflect.ownKeys(r),[first,next]);"# = false := by kernel_rfl
theorem excluded_switch_base : admitted r#"var p=/(?:)/i;p.z=7;Object.defineProperty(other,'lastIndex',{writable:false});var view=Object.getOwnPropertyDescriptors(p);assert.compareArray(Reflect.ownKeys(view),['lastIndex','z']);"# = false := by kernel_rfl
theorem excluded_bad_flag : admitted r#"var p=/(?:)/ii;p.z=7;Object.defineProperty(p,'lastIndex',{writable:false});var view=Object.getOwnPropertyDescriptors(p);assert.compareArray(Reflect.ownKeys(view),['lastIndex','z']);"# = false := by kernel_rfl
theorem excluded_bad_method : admitted r#"var p=/(?:)/i;p.z=7;Object.defineProperty(p,'lastIndex',{writable:false});var view=Object.getOwnPropertyDescriptors(p);assert.compareArray(Object.keys(view),['lastIndex','z']);"# = false := by kernel_rfl
theorem excluded_getter : admitted r#"var data={};data.z=7;data['20']=4;data['2']=3;Object.defineProperty(data,'z',{get:function(){return 0;}});var names=Object.getOwnPropertyDescriptors(data);assert.compareArray(Reflect.ownKeys(names),['2','20','z']);"# = false := by kernel_rfl

#print axioms JsProof.Test262.EnumerateOrderMap.Boundary.excluded_missing
#print axioms JsProof.Test262.EnumerateOrderMap.Boundary.excluded_duplicate
#print axioms JsProof.Test262.EnumerateOrderMap.Boundary.excluded_switch_base
#print axioms JsProof.Test262.EnumerateOrderMap.Boundary.excluded_bad_flag
#print axioms JsProof.Test262.EnumerateOrderMap.Boundary.excluded_bad_method
#print axioms JsProof.Test262.EnumerateOrderMap.Boundary.excluded_getter

end JsProof.Test262.EnumerateOrderMap.Boundary
