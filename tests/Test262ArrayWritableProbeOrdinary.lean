import Test262ArrayWritableProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayWritableProbe.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ArrayWritableProbe.lexAll s | none
  let c ← ArrayWritableProbe.parse ts
  return ArrayWritableProbe.check c

theorem through_setter : checked r#"function readCell() { return data.saved; } function writeCell(v) { data.saved=v; } try { Object.defineProperty(Array.prototype,'3',{get:function(){return 8;}, configurable:true}); var data=[]; Object.defineProperty(data,'3',{get:readCell,set:writeCell,configurable:false}); data[3]=5; verifyEqualTo(data,'3',readCell()); verifyWritable(data,'3','saved'); verifyProperty(data,'3',{enumerable:false,configurable:false,}); } finally { delete Array.prototype[3]; }"# = some true := by kernel_rfl
theorem zero_trial : checked r#"function readCell() { return data.helpVerifySet; } function writeCell(v) { data.helpVerifySet=v; } try { Object.defineProperty(Array.prototype,'3',{get:function(){return 8;}, configurable:true}); var data=[]; Object.defineProperty(data,'3',{get:readCell,set:writeCell,configurable:false}); data[3]=0; verifyEqualTo(data,'3',readCell()); verifyWritable(data,'3','helpVerifySet'); verifyProperty(data,'3',{enumerable:false,configurable:false,}); } finally { delete Array.prototype[3]; }"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ArrayWritableProbe.Ordinary.through_setter
#print axioms JsProof.Test262.ArrayWritableProbe.Ordinary.zero_trial

end JsProof.Test262.ArrayWritableProbe.Ordinary
