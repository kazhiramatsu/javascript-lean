import Test262DescriptorReceiver
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorReceiver.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorReceiver.parse ts
  return DescriptorReceiver.check m helper p

theorem miss : checked .both false r#"var box={}; Array.prototype.value=8; var f=function(x,y){return x+y;}; Object.defineProperty(box,'prop',f); assert.sameValue(box.prop,8);"# = some false := by kernel_rfl
theorem missing_write : checked .both false r#"var token=2; var store=function(v){token=v;}; Math.prop={set:store}; var box={}; Object.defineProperties(box,Math); box.prop=3; assert.sameValue(token,2);"# = some false := by kernel_rfl
theorem flag_wrong : checked .both true r#"var box={}; this.writable=false; Object.defineProperties(box,{prop:this}); verifyProperty(box,'prop',{writable:true});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorReceiver.Wrong.miss
#print axioms JsProof.Test262.DescriptorReceiver.Wrong.missing_write
#print axioms JsProof.Test262.DescriptorReceiver.Wrong.flag_wrong
end JsProof.Test262.DescriptorReceiver.Wrong
