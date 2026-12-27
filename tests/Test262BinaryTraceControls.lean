import Test262Binary
import Test262Reflexivity

/-! Handwritten cross-engine controls for operator evaluation. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BinaryScript.Controls.Trace

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  let p ← parse false ts
  let q ← parse true ts
  let ok := check false p
  guard (ok == check true q)
  return ok

theorem boom : checked r#"function E(){}var t='';assert.throws(E,function(){(function(){t+='L';throw new E();})()-(function(){t+='R';throw new E();})();});assert.sameValue(t,'L');"# = some true := by kernel_rfl
theorem beforeLeft : checked r#"function E(){}var t='';assert.throws(E,function(){(function(){t+='L';return {valueOf:function(){t+='l';return 3;}};})()*(function(){t+='R';throw new E();})();});assert.sameValue(t,'LR');"# = some true := by kernel_rfl
theorem beforeNumber : checked r#"function E(){}var t='';var x={valueOf:function(){t+='a';return Symbol();}};var y={valueOf:function(){t+='b';throw new E();}};assert.throws(E,function(){x+y;});assert.sameValue(t,'ab');"# = some true := by kernel_rfl
theorem numeric : checked r#"function E(){}var t='';var x={valueOf:function(){t+='a';return Symbol();}};var y={valueOf:function(){t+='b';throw new E();}};assert.throws(TypeError,function(){x-y;});assert.sameValue(t,'a');"# = some true := by kernel_rfl
theorem strict : checked r#"var t='';var x={valueOf:function(){t+='x';return 5;}};assert(x!==5);assert.sameValue(t,'');"# = some true := by kernel_rfl
theorem fallbackTrace : checked r#"var t='';var x={valueOf:function(){t+='v';return {};},toString:function(){t+='s';return '4';}};assert(x==4);assert.sameValue(t,'vs');"# = some true := by kernel_rfl
theorem greater : checked r#"var t='';var x={valueOf:function(){t+='x';return 5;}};var y={valueOf:function(){t+='y';return 2;}};assert(x>y);assert.sameValue(t,'yx');"# = some false := by kernel_rfl
theorem shortCircuit : checked r#"var t='';var x={valueOf:function(){t+='x';return 5;}};assert.sameValue(1||x+1,1);assert.sameValue(t,'');"# = some true := by kernel_rfl

end JsProof.Test262.BinaryScript.Controls.Trace

#print axioms JsProof.Test262.BinaryScript.Controls.Trace.boom
#print axioms JsProof.Test262.BinaryScript.Controls.Trace.beforeLeft
#print axioms JsProof.Test262.BinaryScript.Controls.Trace.beforeNumber
#print axioms JsProof.Test262.BinaryScript.Controls.Trace.numeric
#print axioms JsProof.Test262.BinaryScript.Controls.Trace.strict
#print axioms JsProof.Test262.BinaryScript.Controls.Trace.fallbackTrace
#print axioms JsProof.Test262.BinaryScript.Controls.Trace.greater
#print axioms JsProof.Test262.BinaryScript.Controls.Trace.shortCircuit
