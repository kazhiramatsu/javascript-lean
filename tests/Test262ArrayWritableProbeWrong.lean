import Test262ArrayWritableProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayWritableProbe.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ArrayWritableProbe.lexAll s | none
  let c ← ArrayWritableProbe.parse ts
  return ArrayWritableProbe.check c

theorem visible : checked r#"function readCell() { return data.saved; } function writeCell(v) { data.saved=v; } try { Object.defineProperty(Array.prototype,'3',{get:function(){return 8;}, configurable:true}); var data=[]; Object.defineProperty(data,'3',{get:readCell,set:writeCell,configurable:false}); data[3]=7; verifyEqualTo(data,'3',readCell()); verifyWritable(data,'3','saved'); verifyProperty(data,'3',{enumerable:true,configurable:false,}); } finally { delete Array.prototype[3]; }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArrayWritableProbe.Wrong.visible

end JsProof.Test262.ArrayWritableProbe.Wrong
