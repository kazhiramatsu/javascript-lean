import Test262PrototypeChain
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeChain.Helper

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← PrototypeChain.parse ts
  return PrototypeChain.check m helper p

theorem locked : checked .both true r#"var base={}; var state=6; Object.defineProperty(base,'field',{get:function(){return state;}}); var leaf=Object.create(base); verifyNotWritable(leaf,'field','other'); try{leaf.field=7;}catch(e){assert(e instanceof TypeError);} assert.sameValue(leaf.field,6);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.PrototypeChain.Helper.locked
end JsProof.Test262.PrototypeChain.Helper
