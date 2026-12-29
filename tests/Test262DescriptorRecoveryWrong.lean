import Test262DescriptorRecovery
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DescriptorRecovery.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← DescriptorRecovery.parse ts
  return DescriptorRecovery.check m helper p

theorem wrong_snapshot : checked .both true r#"var a=[1,2,3,4]; try{Object.defineProperty(a,'1',{configurable:false}); Object.defineProperties(a,{length:{value:0}});}catch(err){assert(err instanceof TypeError);} verifyEqualTo(a,'length',4);"# = some false := by kernel_rfl
theorem wrong_order : checked .both true r#"var o={}; Object.defineProperty(o,'lock',{value:1}); try{Object.defineProperties(o,{first:{value:2},lock:{value:3},last:{value:4}});}catch(e){assert(e instanceof TypeError); assert(o.hasOwnProperty('last'));}"# = some false := by kernel_rfl
theorem normal : checked .both true r#"var o={}; try{Object.defineProperty(o,'x',{value:1}); throw new Test262Error('normal');}catch(e){assert(e instanceof TypeError);} verifyEqualTo(o,'x',1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorRecovery.Wrong.wrong_snapshot
#print axioms JsProof.Test262.DescriptorRecovery.Wrong.wrong_order
#print axioms JsProof.Test262.DescriptorRecovery.Wrong.normal
end JsProof.Test262.DescriptorRecovery.Wrong
