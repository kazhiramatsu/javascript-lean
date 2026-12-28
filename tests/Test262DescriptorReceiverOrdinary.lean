import Test262DescriptorReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorReceiver.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorReceiver.parse ts
  return DescriptorReceiver.check m helper p

theorem dormant : checked .both false r#"var box={}; Function.prototype.value=7; var f=function(u,v){return u+v;}; Object.defineProperty(box,'prop',f); assert.sameValue(box.prop,7);"# = some true := by kernel_rfl
theorem array_slot : checked .both false r#"var box={}; Array.prototype.configurable=true; var desc=[true,4]; Object.defineProperty(box,'prop',desc); var hit=box.hasOwnProperty('prop'); delete box.prop; assert(hit); assert.sameValue(box.hasOwnProperty('prop'),false);"# = some true := by kernel_rfl
theorem global_read : checked .both false r#"var box={}; this.get=function(){return 17;}; Object.defineProperties(box,{prop:this}); assert.sameValue(box.prop,17);"# = some true := by kernel_rfl
theorem namespace_write : checked .both false r#"var token='a'; var store=function(v){token=v;}; JSON.prop={set:store}; var box={}; Object.defineProperties(box,JSON); box.prop='b'; assert.sameValue(token,'b');"# = some true := by kernel_rfl
theorem function_write : checked .both false r#"var box={}; var mark=0; Function.prototype.set=function(v){mark=v;}; var f=function(){}; Object.defineProperty(box,'prop',f); box.prop=4; assert.sameValue(mark,4);"# = some true := by kernel_rfl
theorem array_walk : checked .both false r#"var box={}; var seen=false; Array.prototype.enumerable=true; var attrs=[3,4]; Object.defineProperty(box,'prop',attrs); for(var name in box){if(name==='prop'){seen=true;}} assert(seen);"# = some true := by kernel_rfl
theorem truth_field : checked .both false r#"var box={}; Object.defineProperty(box,'prop',{configurable:this}); delete box.prop; assert.sameValue(box.hasOwnProperty('prop'),false);"# = some true := by kernel_rfl

theorem stored_truth : checked .both false r#"var box={}; var d={configurable:this}; Object.defineProperty(box,'note',d); delete box.note; assert(!box.hasOwnProperty('note'));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DescriptorReceiver.Ordinary.stored_truth
#print axioms JsProof.Test262.DescriptorReceiver.Ordinary.dormant
#print axioms JsProof.Test262.DescriptorReceiver.Ordinary.array_slot
#print axioms JsProof.Test262.DescriptorReceiver.Ordinary.global_read
#print axioms JsProof.Test262.DescriptorReceiver.Ordinary.namespace_write
#print axioms JsProof.Test262.DescriptorReceiver.Ordinary.function_write
#print axioms JsProof.Test262.DescriptorReceiver.Ordinary.array_walk
#print axioms JsProof.Test262.DescriptorReceiver.Ordinary.truth_field
end JsProof.Test262.DescriptorReceiver.Ordinary
