import Test262Binary
import Test262Reflexivity

/-! Handwritten cross-engine controls for operator evaluation. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BinaryScript.Controls.Exponent

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  let p ← parse false ts
  let q ← parse true ts
  let ok := check false p
  guard (ok == check true q)
  return ok

theorem negativeOdd : checked r#"assert.sameValue((-Infinity)**(-3),-0);"# = some true := by kernel_rfl
theorem negativeEven : checked r#"assert.sameValue((-Infinity)**(-4),0);"# = some true := by kernel_rfl
theorem infiniteOdd : checked r#"assert.sameValue((-Infinity)**3,-Infinity);"# = some true := by kernel_rfl
theorem inverse : checked r#"assert.sameValue((-0)**(-1),-Infinity);"# = some true := by kernel_rfl
theorem evenZero : checked r#"assert.sameValue((-0)**(-2),Infinity);"# = some true := by kernel_rfl
theorem fraction : checked r#"assert.sameValue((-0)**0.5,0);"# = some true := by kernel_rfl
theorem unit : checked r#"assert.sameValue((-1)**Infinity,NaN);"# = some true := by kernel_rfl
theorem belowOne : checked r#"assert.sameValue(0.5**(-Infinity),Infinity);"# = some true := by kernel_rfl
theorem inverseBase : checked r#"assert.sameValue((-1.1)**(-Infinity),0);"# = some true := by kernel_rfl
theorem fractionalExponent : checked r#"assert.sameValue((-2)**0.5,NaN);"# = some true := by kernel_rfl
theorem nanBase : checked r#"assert.sameValue(NaN**(-0),1);"# = some true := by kernel_rfl
theorem nanExponent : checked r#"assert.sameValue(Infinity**NaN,NaN);"# = some true := by kernel_rfl
theorem lostSign : checked r#"assert.sameValue((-0)**3,0);"# = some false := by kernel_rfl
theorem infiniteSign : checked r#"assert.sameValue((-Infinity)**(-Infinity),-0);"# = some false := by kernel_rfl

end JsProof.Test262.BinaryScript.Controls.Exponent

#print axioms JsProof.Test262.BinaryScript.Controls.Exponent.negativeOdd
#print axioms JsProof.Test262.BinaryScript.Controls.Exponent.negativeEven
#print axioms JsProof.Test262.BinaryScript.Controls.Exponent.infiniteOdd
#print axioms JsProof.Test262.BinaryScript.Controls.Exponent.inverse
#print axioms JsProof.Test262.BinaryScript.Controls.Exponent.evenZero
#print axioms JsProof.Test262.BinaryScript.Controls.Exponent.fraction
#print axioms JsProof.Test262.BinaryScript.Controls.Exponent.unit
#print axioms JsProof.Test262.BinaryScript.Controls.Exponent.belowOne
#print axioms JsProof.Test262.BinaryScript.Controls.Exponent.inverseBase
#print axioms JsProof.Test262.BinaryScript.Controls.Exponent.fractionalExponent
#print axioms JsProof.Test262.BinaryScript.Controls.Exponent.nanBase
#print axioms JsProof.Test262.BinaryScript.Controls.Exponent.nanExponent
#print axioms JsProof.Test262.BinaryScript.Controls.Exponent.lostSign
#print axioms JsProof.Test262.BinaryScript.Controls.Exponent.infiniteSign
