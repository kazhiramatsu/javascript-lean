import Test262JSONStringNumber
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONStringNumber.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONStringNumber.lexAll s | none
  let c ← JSONStringNumber.parse ts
  return JSONStringNumber.check c

theorem round_once : checked r#"var points=[[0.3+0.6,"0.8999999999999999"],];for(var j=0;j<points.length;j++){var x=points[j][0];var s=points[j][1];assert.sameValue(JSON.stringify(x),s,"sample "+s);assert.sameValue(JSON.stringify({slot:[x]}),'{"slot":['+s+']}',"sample "+s);}"# = some true := by kernel_rfl
theorem tiny : checked r#"var points=[[1e-323,"1e-323"],];for(var j=0;j<points.length;j++){var x=points[j][0];var s=points[j][1];assert.sameValue(JSON.stringify(x),s,"sample "+s);assert.sameValue(JSON.stringify({slot:[x]}),'{"slot":['+s+']}',"sample "+s);}"# = some true := by kernel_rfl
theorem high : checked r#"var points=[[-3.25E+306,"-3.25e+306"],];for(var j=0;j<points.length;j++){var x=points[j][0];var s=points[j][1];assert.sameValue(JSON.stringify(x),s,"sample "+s);}"# = some true := by kernel_rfl
theorem trailing_zeros : checked r#"var points=[[300000000000000000000,"300000000000000000000"],];for(var j=0;j<points.length;j++){var x=points[j][0];var s=points[j][1];assert.sameValue(JSON.stringify(x),s,"sample "+s);}"# = some true := by kernel_rfl
theorem zero_cancellation : checked r#"var points=[[-0+-0,"0"],[-7+7,"0"],];for(var j=0;j<points.length;j++){var x=points[j][0];var s=points[j][1];assert.sameValue(JSON.stringify(x),s,"sample "+s);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.JSONStringNumber.Ordinary.round_once
#print axioms JsProof.Test262.JSONStringNumber.Ordinary.tiny
#print axioms JsProof.Test262.JSONStringNumber.Ordinary.high
#print axioms JsProof.Test262.JSONStringNumber.Ordinary.trailing_zeros
#print axioms JsProof.Test262.JSONStringNumber.Ordinary.zero_cancellation

end JsProof.Test262.JSONStringNumber.Ordinary
