import Test262ArrayWritableProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayWritableProbe.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ArrayWritableProbe.lexAll s | return false
  return (ArrayWritableProbe.parse ts).isSome

theorem excluded_different : admitted r#"function readCell() { return data.saved; } function writeCell(v) { data.saved=v; } try { Object.defineProperty(Array.prototype,'3',{get:function(){return 8;}, configurable:true}); var data=[]; Object.defineProperty(data,'3',{get:readCell,set:writeCell,configurable:false}); data[3]=5; verifyEqualTo(data,'3',readCell()); verifyWritable(data,'3','other'); verifyProperty(data,'3',{enumerable:false,configurable:false,}); } finally { delete Array.prototype[3]; }"# = false := by kernel_rfl
theorem excluded_lexical : admitted r#"function readCell() { return data.saved; } function writeCell(data) { data.saved=data; } try { Object.defineProperty(Array.prototype,'3',{get:function(){return 8;}, configurable:true}); var data=[]; Object.defineProperty(data,'3',{get:readCell,set:writeCell,configurable:false}); data[3]=5; verifyEqualTo(data,'3',readCell()); verifyWritable(data,'3','saved'); verifyProperty(data,'3',{enumerable:false,configurable:false,}); } finally { delete Array.prototype[3]; }"# = false := by kernel_rfl
theorem excluded_missing_read : admitted r#"function readCell() { return
data.saved; } function writeCell(v) { data.saved=v; } try { Object.defineProperty(Array.prototype,'3',{get:function(){return 8;}, configurable:true}); var data=[]; Object.defineProperty(data,'3',{get:readCell,set:writeCell,configurable:false}); data[3]=5; verifyEqualTo(data,'3',readCell()); verifyWritable(data,'3','saved'); verifyProperty(data,'3',{enumerable:false,configurable:false,}); } finally { delete Array.prototype[3]; }"# = false := by kernel_rfl
theorem excluded_proto : admitted r#"function readCell() { return data.__proto__; } function writeCell(v) { data.__proto__=v; } try { Object.defineProperty(Array.prototype,'3',{get:function(){return 8;}, configurable:true}); var data=[]; Object.defineProperty(data,'3',{get:readCell,set:writeCell,configurable:false}); data[3]=6; verifyEqualTo(data,'3',readCell()); verifyWritable(data,'3','__proto__'); verifyProperty(data,'3',{enumerable:false,configurable:false,}); } finally { delete Array.prototype[3]; }"# = false := by kernel_rfl

#print axioms JsProof.Test262.ArrayWritableProbe.Boundary.excluded_different
#print axioms JsProof.Test262.ArrayWritableProbe.Boundary.excluded_lexical
#print axioms JsProof.Test262.ArrayWritableProbe.Boundary.excluded_missing_read
#print axioms JsProof.Test262.ArrayWritableProbe.Boundary.excluded_proto

end JsProof.Test262.ArrayWritableProbe.Boundary
