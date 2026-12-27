import Test262Binary
import Test262Reflexivity

/-! Handwritten cross-engine controls for operator evaluation. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BinaryScript.Controls.Spelling

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  let p ← parse false ts
  let q ← parse true ts
  let ok := check false p
  guard (ok == check true q)
  return ok

theorem functionNumber : checked r#"assert(Number.isNaN(2*function(){return 0;}));"# = some true := by kernel_rfl
theorem source : checked r#"function f ( ) { return 5; }assert.sameValue(f.toString(),'function f ( ) { return 5; }');"# = some true := by kernel_rfl
theorem lostSpace : checked r#"function f(){return 0;}assert.sameValue(f.toString(),'function f(){ return 0;}');"# = some false := by kernel_rfl
theorem coerce : checked r#"var f=function(){return 2};assert.sameValue('x'+f,'xfunction(){return 2}');"# = some true := by kernel_rfl
theorem change : checked r#"function x(){return 2;}x.valueOf=function(){return 8;};assert.sameValue(x+1,9);"# = some true := by kernel_rfl
theorem anonymous : checked r#"assert.sameValue((function () {return 1}).toString(),'function () {return 1}');"# = some true := by kernel_rfl
theorem method : checked r#"var x={toString:function(){return 9;}};assert.sameValue(x.toString(),9);"# = some true := by kernel_rfl
theorem line : checked r#"var x=function(){
return 7;
};assert.sameValue(x.toString(),'function(){\nreturn 7;\n}');"# = some true := by kernel_rfl
theorem own : checked r#"var x={toString:5};assert.throws(TypeError,function(){x.toString();});"# = some true := by kernel_rfl
theorem empty : checked r#"assert.sameValue(({}).toString(),'[object Object]');"# = some true := by kernel_rfl

end JsProof.Test262.BinaryScript.Controls.Spelling

#print axioms JsProof.Test262.BinaryScript.Controls.Spelling.functionNumber
#print axioms JsProof.Test262.BinaryScript.Controls.Spelling.source
#print axioms JsProof.Test262.BinaryScript.Controls.Spelling.lostSpace
#print axioms JsProof.Test262.BinaryScript.Controls.Spelling.coerce
#print axioms JsProof.Test262.BinaryScript.Controls.Spelling.change
#print axioms JsProof.Test262.BinaryScript.Controls.Spelling.anonymous
#print axioms JsProof.Test262.BinaryScript.Controls.Spelling.method
#print axioms JsProof.Test262.BinaryScript.Controls.Spelling.line
#print axioms JsProof.Test262.BinaryScript.Controls.Spelling.own
#print axioms JsProof.Test262.BinaryScript.Controls.Spelling.empty
