import Test262DescriptorHidden
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorHidden.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorHidden.parse ts
  return DescriptorHidden.check m helper p

theorem empty_walk : checked .both false r#"var t={}; Object.defineProperty(t,'quiet',{value:7,enumerable:false}); var found=t.hasOwnProperty('quiet'); var d=Object.getOwnPropertyDescriptor(t,'quiet'); for(var key in t){assert.notSameValue(key,'quiet');} assert(found); assert.sameValue(d.enumerable,false); assert.sameValue(key,undefined);"# = some true := by kernel_rfl
theorem hidden_getter : checked .both false r#"var box={}; var count=0; var getX=function(){return 7;}; var setX=function(v){count=v;}; Object.defineProperty(box,'quiet',{get:getX,set:setX,enumerable:false,configurable:true}); var d=Object.getOwnPropertyDescriptor(box,'quiet'); for(var k in box){assert.notSameValue(k,'quiet','key');} assert.sameValue(count,0); assert.sameValue(d.enumerable,false);"# = some true := by kernel_rfl
theorem nearer : checked .both false r#"var root={}; Object.defineProperty(root,'x',{value:4,enumerable:true}); var child=Object.create(root); Object.defineProperty(child,'x',{value:1}); Object.defineProperty(root,'ok',{value:9,enumerable:true}); for(var k in child){assert.notSameValue(k,'x');} assert.sameValue(k,'ok');"# = some true := by kernel_rfl
theorem numeric_key : checked .both false r#"var t={}; Object.defineProperty(t,'0',{get:undefined,set:undefined}); for(var p in t){assert.notSameValue(p,'0');} assert(t.hasOwnProperty('0'));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorHidden.Ordinary.empty_walk
#print axioms JsProof.Test262.DescriptorHidden.Ordinary.hidden_getter
#print axioms JsProof.Test262.DescriptorHidden.Ordinary.nearer
#print axioms JsProof.Test262.DescriptorHidden.Ordinary.numeric_key
end JsProof.Test262.DescriptorHidden.Ordinary
