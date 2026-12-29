import Test262PrototypeChain
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeChain.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← PrototypeChain.parse ts
  return PrototypeChain.check m helper p

theorem wrong_flag : checked .both false r#"var base={}; Object.defineProperty(base,'field',{value:2}); var leaf=Object.create(base); var seen=false; for(var p in leaf){if(p==='field'){seen=true;}} assert(seen);"# = some false := by kernel_rfl
theorem wrong_receiver : checked .both false r#"var base={}; Object.defineProperty(base,'field',{value:1,writable:true}); var leaf=Object.create(base); leaf.field=4; assert.sameValue(base.field,4);"# = some false := by kernel_rfl
theorem wrong_owner : checked .both true r#"var base={}; Object.defineProperty(base,'field',{value:true}); var leaf=Object.create(base); verifyNotWritable(leaf,'field','check'); assert(leaf.hasOwnProperty('field'));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeChain.Wrong.wrong_flag
#print axioms JsProof.Test262.PrototypeChain.Wrong.wrong_receiver
#print axioms JsProof.Test262.PrototypeChain.Wrong.wrong_owner
end JsProof.Test262.PrototypeChain.Wrong
