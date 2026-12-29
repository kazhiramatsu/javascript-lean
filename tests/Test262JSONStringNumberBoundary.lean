import Test262JSONStringNumber
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONStringNumber.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONStringNumber.lexAll s | return false
  return (JSONStringNumber.parse ts).isSome

theorem excluded_bad_exp : admitted r#"var points=[[2e- 3,"0.002"],];for(var j=0;j<points.length;j++){var x=points[j][0];var s=points[j][1];assert.sameValue(JSON.stringify(x),s,"sample "+s);}"# = false := by kernel_rfl
theorem excluded_leading : admitted r#"var points=[[012,"12"],];for(var j=0;j<points.length;j++){var x=points[j][0];var s=points[j][1];assert.sameValue(JSON.stringify(x),s,"sample "+s);}"# = false := by kernel_rfl
theorem excluded_identifier : admitted r#"var points=[[3e5x,"3e5"],];for(var j=0;j<points.length;j++){var x=points[j][0];var s=points[j][1];assert.sameValue(JSON.stringify(x),s,"sample "+s);}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var JSON=[[1,"1"],];for(var j=0;j<JSON.length;j++){var x=JSON[j][0];var s=JSON[j][1];assert.sameValue(JSON.stringify(x),s,"sample "+s);}"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"var points=[[1,"1"],];for(var j=0;j<points.length;j++){var x=points[j][0];var s=points[j][1];assert.sameValue(JSON.stringify(s),s,"sample "+s);}"# = false := by kernel_rfl
theorem excluded_increment : admitted r#"var points=[[1,"1"],];for(var j=0;j<points.length;j
++){var x=points[j][0];var s=points[j][1];assert.sameValue(JSON.stringify(x),s,"sample "+s);}"# = false := by kernel_rfl
theorem excluded_swap : admitted r#"var points=[[1,"1"],];for(var j=0;j<points.length;j++){var x=points[j][1];var s=points[j][1];assert.sameValue(JSON.stringify(x),s,"sample "+s);}"# = false := by kernel_rfl
theorem excluded_exotic : admitted r#"var points=[[1,"1"],];for(var j=0;j<points.length;j++){var x=points[j][0];var s=points[j][1];assert.sameValue(JSON.stringify({__proto__:x}),s,"sample "+s);}"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"var points=[[1,"1"],];for(var j=0;j<points.length;j++){var x=points[j][0];var s=points[j][1];assert.sameValue(JSON.stringify([,x]),s,"sample "+s);}"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var points=[[1,"1"],];for(var j=0;j<points.length;j++){var x=points[j][0];var x=points[j][1];assert.sameValue(JSON.stringify(x),s,"sample "+s);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONStringNumber.Boundary.excluded_bad_exp
#print axioms JsProof.Test262.JSONStringNumber.Boundary.excluded_leading
#print axioms JsProof.Test262.JSONStringNumber.Boundary.excluded_identifier
#print axioms JsProof.Test262.JSONStringNumber.Boundary.excluded_shadow
#print axioms JsProof.Test262.JSONStringNumber.Boundary.excluded_unbound
#print axioms JsProof.Test262.JSONStringNumber.Boundary.excluded_increment
#print axioms JsProof.Test262.JSONStringNumber.Boundary.excluded_swap
#print axioms JsProof.Test262.JSONStringNumber.Boundary.excluded_exotic
#print axioms JsProof.Test262.JSONStringNumber.Boundary.excluded_hole
#print axioms JsProof.Test262.JSONStringNumber.Boundary.excluded_duplicate

end JsProof.Test262.JSONStringNumber.Boundary
