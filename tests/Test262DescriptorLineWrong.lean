import Test262DescriptorLine
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorLine.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorLine.parse ts
  return DescriptorLine.check m helper p

theorem lost_value : checked .both false r#"var rec={};var desc={value:7}
Object.defineProperty(rec,"x",desc);assert.sameValue(rec.x,8);"# = some false := by kernel_rfl
theorem missing_identity : checked .both false r#"var rec={};var fn=function(){return 9;}
var desc={get:fn};Object.defineProperty(rec,"p",desc);assert.throws(TypeError,function(){Object.defineProperty(rec,"p",{get:undefined});});var after=Object.getOwnPropertyDescriptor(rec,"p");assert.sameValue(after.get,undefined);"# = some false := by kernel_rfl
theorem invented_slot : checked .both false r#"var rec={};var write=function(v){}/*
*/var desc={set:write,writable:true};assert.throws(TypeError,function(){Object.defineProperty(rec,"bad",desc);});assert(rec.hasOwnProperty("bad"));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorLine.Wrong.lost_value
#print axioms JsProof.Test262.DescriptorLine.Wrong.missing_identity
#print axioms JsProof.Test262.DescriptorLine.Wrong.invented_slot
end JsProof.Test262.DescriptorLine.Wrong
