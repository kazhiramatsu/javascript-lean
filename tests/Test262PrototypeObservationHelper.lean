import Test262PrototypeObservation
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.PrototypeObservation.Helper

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← PrototypeObservation.parse ts
  return PrototypeObservation.check m helper p

theorem readonly : checked .both true r#"Object.defineProperty(Object.prototype,'item',{value:7}); verifyNotWritable(JSON,'item','other'); assert.sameValue(JSON.item,7); assert(!JSON.hasOwnProperty('item'));"# = some true := by kernel_rfl
theorem inherited_get : checked .both true r#"var f=function(){}; Object.defineProperty(Function.prototype,'item',{get:function(){return 'inherited';}}); var g=f.bind({}); verifyNotWritable(g,'item','different'); assert.sameValue(g.item,'inherited');;"# = some true := by kernel_rfl
theorem dirty : checked .both true r#"Object.defineProperty(Object.prototype,'item',{value:2,writable:true}); verifyNotWritable(JSON,'item','other'); assert(JSON.hasOwnProperty('item')); assert.sameValue(JSON.item,1);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.PrototypeObservation.Helper.readonly
#print axioms JsProof.Test262.PrototypeObservation.Helper.inherited_get
#print axioms JsProof.Test262.PrototypeObservation.Helper.dirty
end JsProof.Test262.PrototypeObservation.Helper
