import Test262Binary
import Test262Reflexivity

/-! Handwritten cross-engine controls for operator evaluation. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BinaryScript.Controls.Comparison

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  let p ← parse false ts
  let q ← parse true ts
  let ok := check false p
  guard (ok == check true q)
  return ok

theorem rounding : checked r#"assert(9007199254740993n>9007199254740993);"# = some true := by kernel_rfl
theorem noRounding : checked r#"assert(9007199254740993n==9007199254740993);"# = some false := by kernel_rfl
theorem fraction : checked r#"assert(-2n < -1.5);"# = some true := by kernel_rfl
theorem invalidLess : checked r#"assert.sameValue('x'<=2n,false);"# = some true := by kernel_rfl
theorem invalidGreater : checked r#"assert.sameValue('x'>=2n,false);"# = some true := by kernel_rfl
theorem nanLess : checked r#"assert.sameValue(3<=NaN,false);"# = some true := by kernel_rfl
theorem surrogate : checked r#"assert('\uD83D\uDE00' < '\uE000');"# = some true := by kernel_rfl
theorem signed : checked r#"assert(-0===0);"# = some true := by kernel_rfl
theorem coerceBig : checked r#"assert('0b110'==6n);"# = some true := by kernel_rfl
theorem coerceNumber : checked r#"assert(''==false);"# = some true := by kernel_rfl
theorem strictBig : checked r#"assert(2n===2);"# = some false := by kernel_rfl

end JsProof.Test262.BinaryScript.Controls.Comparison

#print axioms JsProof.Test262.BinaryScript.Controls.Comparison.rounding
#print axioms JsProof.Test262.BinaryScript.Controls.Comparison.noRounding
#print axioms JsProof.Test262.BinaryScript.Controls.Comparison.fraction
#print axioms JsProof.Test262.BinaryScript.Controls.Comparison.invalidLess
#print axioms JsProof.Test262.BinaryScript.Controls.Comparison.invalidGreater
#print axioms JsProof.Test262.BinaryScript.Controls.Comparison.nanLess
#print axioms JsProof.Test262.BinaryScript.Controls.Comparison.surrogate
#print axioms JsProof.Test262.BinaryScript.Controls.Comparison.signed
#print axioms JsProof.Test262.BinaryScript.Controls.Comparison.coerceBig
#print axioms JsProof.Test262.BinaryScript.Controls.Comparison.coerceNumber
#print axioms JsProof.Test262.BinaryScript.Controls.Comparison.strictBig
