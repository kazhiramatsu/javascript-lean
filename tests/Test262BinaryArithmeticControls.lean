import Test262Binary
import Test262Reflexivity

/-! Handwritten cross-engine controls for operator evaluation. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BinaryScript.Controls.Arithmetic

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  let p ← parse false ts
  let q ← parse true ts
  let ok := check false p
  guard (ok == check true q)
  return ok

theorem precedence : checked r#"assert.sameValue(2+3*4,14);"# = some true := by kernel_rfl
theorem grouping : checked r#"assert.sameValue((2+3)*4,14);"# = some false := by kernel_rfl
theorem zeroSign : checked r#"assert.sameValue(-0/2,-0);"# = some true := by kernel_rfl
theorem wrongSign : checked r#"assert.sameValue(-0/2,0);"# = some false := by kernel_rfl
theorem notNumeric : checked r#"assert.sameValue(0/0,NaN);"# = some true := by kernel_rfl
theorem wordWrap : checked r#"assert.sameValue(0xffffffff>>>1,2147483647);"# = some true := by kernel_rfl
theorem shiftMasks : checked r#"assert.sameValue(3<<-31,6);"# = some true := by kernel_rfl
theorem remainder : checked r#"assert.sameValue(-15%7,-1);"# = some true := by kernel_rfl

end JsProof.Test262.BinaryScript.Controls.Arithmetic

#print axioms JsProof.Test262.BinaryScript.Controls.Arithmetic.precedence
#print axioms JsProof.Test262.BinaryScript.Controls.Arithmetic.grouping
#print axioms JsProof.Test262.BinaryScript.Controls.Arithmetic.zeroSign
#print axioms JsProof.Test262.BinaryScript.Controls.Arithmetic.wrongSign
#print axioms JsProof.Test262.BinaryScript.Controls.Arithmetic.notNumeric
#print axioms JsProof.Test262.BinaryScript.Controls.Arithmetic.wordWrap
#print axioms JsProof.Test262.BinaryScript.Controls.Arithmetic.shiftMasks
#print axioms JsProof.Test262.BinaryScript.Controls.Arithmetic.remainder
