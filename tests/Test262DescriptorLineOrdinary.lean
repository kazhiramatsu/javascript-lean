import Test262DescriptorLine
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorLine.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorLine.parse ts
  return DescriptorLine.check m helper p

theorem locked_identity : checked .both false r#"var rec={};var fn=function(){return 9;}
var desc={get:fn};Object.defineProperty(rec,"p",desc);assert.throws(TypeError,function(){Object.defineProperty(rec,"p",{get:undefined});});var after=Object.getOwnPropertyDescriptor(rec,"p");assert.sameValue(after.get,fn);assert.sameValue(rec.p,9);"# = some true := by kernel_rfl
theorem comment_break : checked .both false r#"var rec={};var write=function(v){}/*
*/var desc={set:write,writable:true};assert.throws(TypeError,function(){Object.defineProperty(rec,"bad",desc);});assert.sameValue(rec.hasOwnProperty("bad"),false);"# = some true := by kernel_rfl
theorem direct_access : checked .both false r#"var rec={};var desc={value:7}
Object.defineProperty(rec,"x",desc);assert.sameValue(rec.x,7);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorLine.Ordinary.locked_identity
#print axioms JsProof.Test262.DescriptorLine.Ordinary.comment_break
#print axioms JsProof.Test262.DescriptorLine.Ordinary.direct_access
end JsProof.Test262.DescriptorLine.Ordinary
