import Test262Binary
import Test262Reflexivity

/-! Handwritten cross-engine controls for operator evaluation. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 28000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BinaryScript.Controls.Big

private def checked (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  let p ← parse false ts
  let q ← parse true ts
  let ok := check false p
  guard (ok == check true q)
  return ok

theorem association : checked r#"assert.sameValue(2n**3n**2n,512n);"# = some true := by kernel_rfl
theorem wrongAssociation : checked r#"assert.sameValue(2n**3n**2n,64n);"# = some false := by kernel_rfl
theorem conjunction : checked r#"assert.sameValue(-5n&-13n,-13n);"# = some true := by kernel_rfl
theorem disjunction : checked r#"assert.sameValue(-5n|12n,-1n);"# = some true := by kernel_rfl
theorem exclusive : checked r#"assert.sameValue(-5n^12n,-9n);"# = some true := by kernel_rfl
theorem negativeReverse : checked r#"assert.sameValue(-5n<<-2n,-2n);"# = some true := by kernel_rfl
theorem negativeDiv : checked r#"assert.sameValue(-5n/2n,-2n);"# = some true := by kernel_rfl
theorem negativeRem : checked r#"assert.sameValue(-5n%2n,-1n);"# = some true := by kernel_rfl
theorem unsigned : checked r#"assert.throws(TypeError,()=>{1n>>>2n;});"# = some true := by kernel_rfl
theorem negativeExp : checked r#"assert.throws(RangeError,function(){return 2n ** -1n;});"# = some true := by kernel_rfl
theorem mixed : checked r#"assert.throws(TypeError,()=>{1n+1;});"# = some true := by kernel_rfl
theorem exceptionType : checked r#"assert.throws(TypeError,()=>{1n/0n;});"# = some false := by kernel_rfl

end JsProof.Test262.BinaryScript.Controls.Big

#print axioms JsProof.Test262.BinaryScript.Controls.Big.association
#print axioms JsProof.Test262.BinaryScript.Controls.Big.wrongAssociation
#print axioms JsProof.Test262.BinaryScript.Controls.Big.conjunction
#print axioms JsProof.Test262.BinaryScript.Controls.Big.disjunction
#print axioms JsProof.Test262.BinaryScript.Controls.Big.exclusive
#print axioms JsProof.Test262.BinaryScript.Controls.Big.negativeReverse
#print axioms JsProof.Test262.BinaryScript.Controls.Big.negativeDiv
#print axioms JsProof.Test262.BinaryScript.Controls.Big.negativeRem
#print axioms JsProof.Test262.BinaryScript.Controls.Big.unsigned
#print axioms JsProof.Test262.BinaryScript.Controls.Big.negativeExp
#print axioms JsProof.Test262.BinaryScript.Controls.Big.mixed
#print axioms JsProof.Test262.BinaryScript.Controls.Big.exceptionType
