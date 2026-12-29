import Test262DescriptorRepeat
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorRepeat.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DescriptorRepeat.lexAll s | return false
  return (DescriptorRepeat.parse ts).isSome

theorem excluded_asi_return : admitted r#"function agrees(x,y){return /*
*/ (x.value===y.value && x.enumerable===y.enumerable && x.writable===y.writable && x.configurable===y.configurable);} var obj={}; obj["n"]=8; var x=Object.getOwnPropertyDescriptor(obj,"n"); var cfg={value:8,enumerable:true,writable:true,configurable:true}; Object.defineProperty(obj,"n",cfg); var y=Object.getOwnPropertyDescriptor(obj,"n"); assert.sameValue(agrees(x,y),true);"# = false := by kernel_rfl
theorem excluded_loose_spaced : admitted r#"function same(a,b){ return (a.get = = b.get && a.enumerable == b.enumerable && a.configurable == b.configurable); } var holder={}; var info={get:function(){},enumerable:false,configurable:false}; Object.defineProperty(holder,"read",info); var a=Object.getOwnPropertyDescriptor(holder,"read"); Object.defineProperty(holder,"read",info); var b=Object.getOwnPropertyDescriptor(holder,"read"); assert.sameValue(same(a,b),true,"getter identity");"# = false := by kernel_rfl
theorem excluded_wrong_argument : admitted r#"function agrees(x,y){return (x.value===y.value && x.enumerable===y.enumerable && x.writable===y.writable && x.configurable===y.configurable);} var obj={}; obj["n"]=8; var x=Object.getOwnPropertyDescriptor(obj,"n"); var cfg={value:8,enumerable:true,writable:true,configurable:true}; Object.defineProperty(obj,"n",cfg); var y=Object.getOwnPropertyDescriptor(obj,"n"); assert.sameValue(agrees(x,x),true);"# = false := by kernel_rfl
theorem excluded_alias_snapshot : admitted r#"function same(a,b){ return (a.get == b.get && a.enumerable == b.enumerable && a.configurable == b.configurable); } var holder={}; var info={get:function(){},enumerable:false,configurable:false}; Object.defineProperty(holder,"read",info); var a=Object.getOwnPropertyDescriptor(holder,"read"); Object.defineProperty(holder,"read",info); var a=Object.getOwnPropertyDescriptor(holder,"read"); assert.sameValue(same(a,b),true,"getter identity");"# = false := by kernel_rfl
theorem excluded_getter_body : admitted r#"function same(a,b){ return (a.get == b.get && a.enumerable == b.enumerable && a.configurable == b.configurable); } var holder={}; var info={get:function(){throw 2;},enumerable:false,configurable:false}; Object.defineProperty(holder,"read",info); var a=Object.getOwnPropertyDescriptor(holder,"read"); Object.defineProperty(holder,"read",info); var b=Object.getOwnPropertyDescriptor(holder,"read"); assert.sameValue(same(a,b),true,"getter identity");"# = false := by kernel_rfl
theorem excluded_prototype : admitted r#"function agrees(x,y){return (x.value===y.value && x.enumerable===y.enumerable && x.writable===y.writable && x.configurable===y.configurable);} var obj={}; obj["__proto__"]=8; var x=Object.getOwnPropertyDescriptor(obj,"__proto__"); var cfg={value:8,enumerable:true,writable:true,configurable:true}; Object.defineProperty(obj,"__proto__",cfg); var y=Object.getOwnPropertyDescriptor(obj,"__proto__"); assert.sameValue(agrees(x,y),true);"# = false := by kernel_rfl
theorem excluded_method_shadow : admitted r#"function assert(x,y){return (x.value===y.value && x.enumerable===y.enumerable && x.writable===y.writable && x.configurable===y.configurable);} var obj={}; obj["n"]=8; var x=Object.getOwnPropertyDescriptor(obj,"n"); var cfg={value:8,enumerable:true,writable:true,configurable:true}; Object.defineProperty(obj,"n",cfg); var y=Object.getOwnPropertyDescriptor(obj,"n"); assert.sameValue(assert(x,y),true);"# = false := by kernel_rfl
theorem excluded_different_key : admitted r#"function agrees(x,y){return (x.value===y.value && x.enumerable===y.enumerable && x.writable===y.writable && x.configurable===y.configurable);} var obj={}; obj["n"]=8; var x=Object.getOwnPropertyDescriptor(obj,"n"); var cfg={value:8,enumerable:true,writable:true,configurable:true}; Object.defineProperty(obj,"m",cfg); var y=Object.getOwnPropertyDescriptor(obj,"n"); assert.sameValue(agrees(x,y),true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorRepeat.Boundary.excluded_asi_return
#print axioms JsProof.Test262.DescriptorRepeat.Boundary.excluded_loose_spaced
#print axioms JsProof.Test262.DescriptorRepeat.Boundary.excluded_wrong_argument
#print axioms JsProof.Test262.DescriptorRepeat.Boundary.excluded_alias_snapshot
#print axioms JsProof.Test262.DescriptorRepeat.Boundary.excluded_getter_body
#print axioms JsProof.Test262.DescriptorRepeat.Boundary.excluded_prototype
#print axioms JsProof.Test262.DescriptorRepeat.Boundary.excluded_method_shadow
#print axioms JsProof.Test262.DescriptorRepeat.Boundary.excluded_different_key

end JsProof.Test262.DescriptorRepeat.Boundary
