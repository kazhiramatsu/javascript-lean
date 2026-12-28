import Test262DescriptorLine
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorLine.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (DescriptorLine.parse ts).isSome

theorem excluded_absent_break : admitted r#"var rec={};var desc={value:7} Object.defineProperty(rec,"x",desc);assert.sameValue(rec.x,7);"# = false := by kernel_rfl
theorem excluded_comment_space : admitted r#"var rec={};var write=function(v){}/* */var desc={set:write,writable:true};assert.throws(TypeError,function(){Object.defineProperty(rec,"bad",desc);});assert.sameValue(rec.hasOwnProperty('bad'),false);"# = false := by kernel_rfl
theorem excluded_newline_return : admitted r#"var rec={};var fn=function(){return
9;}
var desc={get:fn};Object.defineProperty(rec,"p",desc);assert.throws(TypeError,function(){Object.defineProperty(rec,"p",{get:undefined});});var after=Object.getOwnPropertyDescriptor(rec,"p");assert.sameValue(rec.p,undefined);"# = false := by kernel_rfl
theorem excluded_dot_continuation : admitted r#"var rec={}
.x;assert.sameValue(rec,undefined);"# = false := by kernel_rfl
theorem excluded_call_continuation : admitted r#"var f=function(){return 4;}
();assert.sameValue(f,4);"# = false := by kernel_rfl
theorem excluded_overlong : admitted r#"var rec={};var desc={value:7}
Object.defineProperty(rec,"x",desc);assert.sameValue(rec.x,7);while(false){}"# = false := by kernel_rfl
theorem excluded_wrong_triple : admitted r#"var rec={};var desc={value:7}
Object.defineProperty(rec,"x",desc);assert(rec.x = == 7);"# = false := by kernel_rfl
theorem excluded_restricted_throw : admitted r#"var rec={};var desc={value:7}
Object.defineProperty(rec,"x",desc);assert.throws(TypeError,function(){throw
1;});"# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorLine.Boundary.excluded_absent_break
#print axioms JsProof.Test262.DescriptorLine.Boundary.excluded_comment_space
#print axioms JsProof.Test262.DescriptorLine.Boundary.excluded_newline_return
#print axioms JsProof.Test262.DescriptorLine.Boundary.excluded_dot_continuation
#print axioms JsProof.Test262.DescriptorLine.Boundary.excluded_call_continuation
#print axioms JsProof.Test262.DescriptorLine.Boundary.excluded_overlong
#print axioms JsProof.Test262.DescriptorLine.Boundary.excluded_wrong_triple
#print axioms JsProof.Test262.DescriptorLine.Boundary.excluded_restricted_throw
end JsProof.Test262.DescriptorLine.Boundary
