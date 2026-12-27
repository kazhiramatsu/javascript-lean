import Test262Binary
import Test262Reflexivity

/-! Handwritten cross-engine controls for operator evaluation. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BinaryScript.Controls.Object

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  let p ← parse false ts
  let q ← parse true ts
  let ok := check false p
  guard (ok == check true q)
  return ok

theorem nativeText : checked r#"assert.sameValue(new Object()+'!', '[object Object]!');"# = some true := by kernel_rfl
theorem inheritedValue : checked r#"assert.sameValue(Object() == NaN,false);"# = some true := by kernel_rfl
theorem nativeWrong : checked r#"assert.sameValue(Object() == 0,true);"# = some false := by kernel_rfl
theorem fallback : checked r#"var x={valueOf:function(){return {};},toString:function(){return 7;}};assert.sameValue(x+2,9);"# = some true := by kernel_rfl
theorem skipNoncallable : checked r#"var x={valueOf:6,toString:function(){return '1';}};assert.sameValue(x+2,'12');"# = some true := by kernel_rfl
theorem order : checked r#"var x={valueOf:function(){return 4;},toString:function(){throw 'early';}};assert.sameValue(x+2,6);"# = some true := by kernel_rfl
theorem receiver : checked r#"var x={valueOf:function(){return this;},toString:function(){return true;}};assert.sameValue(x-0,1);"# = some true := by kernel_rfl
theorem rejectBoth : checked r#"var x={valueOf:function(){return {};},toString:function(){return this;}};assert.throws(TypeError,function(){x+0;});"# = some true := by kernel_rfl
theorem alias : checked r#"var x={prop:3};var y=x;y.prop=8;assert.sameValue(x.prop,8);"# = some true := by kernel_rfl
theorem capture : checked r#"var x={prop:1};var old=x;var y={prop:2};x.prop=(x=y,4);assert.sameValue(old.prop,4);assert.sameValue(y.prop,2);"# = some true := by kernel_rfl
theorem stale : checked r#"var x={prop:1};var y={prop:2};x.prop=(x=y,4);assert.sameValue(y.prop,4);"# = some false := by kernel_rfl
theorem failedWrite : checked r#"var x={prop:1};var f=function(){throw 'bad';};try{x.prop=f();throw new Test262Error('bad');}catch(e){if(e!=='bad'){throw new Test262Error('wrong');}}assert.sameValue(x.prop,1);"# = some true := by kernel_rfl

end JsProof.Test262.BinaryScript.Controls.Object

#print axioms JsProof.Test262.BinaryScript.Controls.Object.nativeText
#print axioms JsProof.Test262.BinaryScript.Controls.Object.inheritedValue
#print axioms JsProof.Test262.BinaryScript.Controls.Object.nativeWrong
#print axioms JsProof.Test262.BinaryScript.Controls.Object.fallback
#print axioms JsProof.Test262.BinaryScript.Controls.Object.skipNoncallable
#print axioms JsProof.Test262.BinaryScript.Controls.Object.order
#print axioms JsProof.Test262.BinaryScript.Controls.Object.receiver
#print axioms JsProof.Test262.BinaryScript.Controls.Object.rejectBoth
#print axioms JsProof.Test262.BinaryScript.Controls.Object.alias
#print axioms JsProof.Test262.BinaryScript.Controls.Object.capture
#print axioms JsProof.Test262.BinaryScript.Controls.Object.stale
#print axioms JsProof.Test262.BinaryScript.Controls.Object.failedWrite
