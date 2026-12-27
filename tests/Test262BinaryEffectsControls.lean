import Test262Binary
import Test262Reflexivity

/-! Handwritten cross-engine controls for operator evaluation. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BinaryScript.Controls.Effects

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  let p ← parse false ts
  let q ← parse true ts
  let ok := check false p
  guard (ok == check true q)
  return ok

theorem leftFirst : checked r#"var x=1;assert.sameValue((x=2)+(x=x+1),5);assert.sameValue(x,3);"# = some true := by kernel_rfl
theorem order : checked r#"var x=1;assert.sameValue((x=2)+(x=x+1),4);"# = some false := by kernel_rfl
theorem skip : checked r#"var x=0;assert.sameValue(0&&(x=1),0);assert.sameValue(x,0);"# = some true := by kernel_rfl
theorem earlyLookup : checked r#"var x=0;assert.throws(ReferenceError,()=>{z+(x=1);});assert.sameValue(x,0);"# = some true := by kernel_rfl
theorem lateConversion : checked r#"var x=0;assert.throws(TypeError,()=>{Symbol()+(x=4);});assert.sameValue(x,4);"# = some true := by kernel_rfl
theorem unbox : checked r#"var x=new Number(7);assert(x==7);assert(x!==7);"# = some true := by kernel_rfl
theorem distinct : checked r#"assert.notSameValue(new Boolean(true),new Boolean(true));"# = some true := by kernel_rfl
theorem alias : checked r#"var x=Object(2);assert.sameValue(Object(x),x);"# = some true := by kernel_rfl
theorem hoisting : checked r#"assert.sameValue(x,undefined);var x=2;"# = some true := by kernel_rfl
theorem throwLater : checked r#"if(1!==1){throw new Test262Error('left');}else{if(true){throw new Test262Error('right');}}"# = some false := by kernel_rfl
theorem throughEval : checked r#"var x=4;assert.sameValue(eval('x*2'),8);"# = some true := by kernel_rfl

end JsProof.Test262.BinaryScript.Controls.Effects

#print axioms JsProof.Test262.BinaryScript.Controls.Effects.leftFirst
#print axioms JsProof.Test262.BinaryScript.Controls.Effects.order
#print axioms JsProof.Test262.BinaryScript.Controls.Effects.skip
#print axioms JsProof.Test262.BinaryScript.Controls.Effects.earlyLookup
#print axioms JsProof.Test262.BinaryScript.Controls.Effects.lateConversion
#print axioms JsProof.Test262.BinaryScript.Controls.Effects.unbox
#print axioms JsProof.Test262.BinaryScript.Controls.Effects.distinct
#print axioms JsProof.Test262.BinaryScript.Controls.Effects.alias
#print axioms JsProof.Test262.BinaryScript.Controls.Effects.hoisting
#print axioms JsProof.Test262.BinaryScript.Controls.Effects.throwLater
#print axioms JsProof.Test262.BinaryScript.Controls.Effects.throughEval
