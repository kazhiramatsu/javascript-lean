import Test262PrototypeObservation
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeObservation.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← PrototypeObservation.parse ts
  return PrototypeObservation.check m helper p

theorem wrong_listing : checked .both false r#"Object.defineProperty(Object.prototype,'item',{value:true}); var seen=false; for(var k in Math){if(k==='item'){seen=true;}} assert(seen);"# = some false := by kernel_rfl
theorem wrong_owner : checked .both false r#"var f=function(){}; Object.defineProperty(Function.prototype,'item',{value:7}); var g=f.bind({}); assert(g.hasOwnProperty('item'));"# = some false := by kernel_rfl
theorem different_key : checked .both true r#"Object.defineProperty(Object.prototype,'item',{value:7,writable:true}); verifyNotWritable(JSON,'item','other'); assert(!JSON.hasOwnProperty('item'));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.PrototypeObservation.Wrong.wrong_listing
#print axioms JsProof.Test262.PrototypeObservation.Wrong.wrong_owner
#print axioms JsProof.Test262.PrototypeObservation.Wrong.different_key
end JsProof.Test262.PrototypeObservation.Wrong
