import Test262JSONStringNumber
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONStringNumber.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := JSONStringNumber.lexAll s | none
  let c ← JSONStringNumber.parse ts
  return JSONStringNumber.check c

theorem wrong_fraction : checked r#"var points=[[0.3+0.6,"0.9"],];for(var j=0;j<points.length;j++){var x=points[j][0];var s=points[j][1];assert.sameValue(JSON.stringify(x),s,"sample "+s);}"# = some false := by kernel_rfl
theorem wrong_notation : checked r#"var points=[[7.3e+8,"7.3e+8"],];for(var j=0;j<points.length;j++){var x=points[j][0];var s=points[j][1];assert.sameValue(JSON.stringify(x),s,"sample "+s);}"# = some false := by kernel_rfl
theorem wrong_nested : checked r#"var points=[[-0,"0"],];for(var j=0;j<points.length;j++){var x=points[j][0];var s=points[j][1];assert.sameValue(JSON.stringify([x,x]),'['+s+']',"sample "+s);}"# = some false := by kernel_rfl
theorem wrong_sign : checked r#"var points=[[-0,"-0"],];for(var j=0;j<points.length;j++){var x=points[j][0];var s=points[j][1];assert.sameValue(JSON.stringify(x),s,"sample "+s);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.JSONStringNumber.Wrong.wrong_fraction
#print axioms JsProof.Test262.JSONStringNumber.Wrong.wrong_notation
#print axioms JsProof.Test262.JSONStringNumber.Wrong.wrong_nested
#print axioms JsProof.Test262.JSONStringNumber.Wrong.wrong_sign

end JsProof.Test262.JSONStringNumber.Wrong
