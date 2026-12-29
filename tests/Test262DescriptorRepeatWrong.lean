import Test262DescriptorRepeat
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorRepeat.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DescriptorRepeat.lexAll s | none
  let c ← DescriptorRepeat.parse ts
  return DescriptorRepeat.check c

theorem lost_writable : checked r#"function agrees(x,y){return (x.value===y.value && x.enumerable===y.enumerable && x.writable===y.writable && x.configurable===y.configurable);} var obj={}; obj["n"]=8; var x=Object.getOwnPropertyDescriptor(obj,"n"); var cfg={value:8,enumerable:true,writable:false,configurable:true}; Object.defineProperty(obj,"n",cfg); var y=Object.getOwnPropertyDescriptor(obj,"n"); assert.sameValue(agrees(x,y),true);"# = some false := by kernel_rfl
theorem different_getter : checked r#"function same(a,b){ return (a.get == b.get && a.enumerable == b.enumerable && a.configurable == b.configurable); } var holder={}; var info={get:function(){},enumerable:false,configurable:false}; Object.defineProperty(holder,"read",info); var a=Object.getOwnPropertyDescriptor(holder,"read"); Object.defineProperty(holder,"read",info); var b=Object.getOwnPropertyDescriptor(holder,"read"); assert.sameValue(same(a,b),false,"getter identity");"# = some false := by kernel_rfl
theorem lost_enumerable : checked r#"function agrees(x,y){return (x.value===y.value && x.enumerable===y.enumerable && x.writable===y.writable && x.configurable===y.configurable);} var obj={}; obj["n"]=8; var x=Object.getOwnPropertyDescriptor(obj,"n"); var cfg={value:8,enumerable:false,writable:true,configurable:true}; Object.defineProperty(obj,"n",cfg); var y=Object.getOwnPropertyDescriptor(obj,"n"); assert.sameValue(agrees(x,y),true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorRepeat.Wrong.lost_writable
#print axioms JsProof.Test262.DescriptorRepeat.Wrong.different_getter
#print axioms JsProof.Test262.DescriptorRepeat.Wrong.lost_enumerable

end JsProof.Test262.DescriptorRepeat.Wrong
