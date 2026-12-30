import Test262DateFractionWrite
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateFractionWrite.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateFractionWrite.lexAll s | return false
  return (DateFractionWrite.parse ts).isSome

theorem excluded_extra_argument : admitted r#"new Date(0).setUTCMonth(2.8,3);"# = false := by kernel_rfl
theorem excluded_not_calendar : admitted r#"new Date(0).setTime(1.25);"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"Date(0).setMonth(1.25);"# = false := by kernel_rfl
theorem excluded_dynamic : admitted r#"new Date(0).setMonth(x);"# = false := by kernel_rfl
theorem excluded_invalid_method : admitted r#"new Date(0).setUTCDay(1.25);"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateFractionWrite.Boundary.excluded_extra_argument
#print axioms JsProof.Test262.DateFractionWrite.Boundary.excluded_not_calendar
#print axioms JsProof.Test262.DateFractionWrite.Boundary.excluded_unbound
#print axioms JsProof.Test262.DateFractionWrite.Boundary.excluded_dynamic
#print axioms JsProof.Test262.DateFractionWrite.Boundary.excluded_invalid_method

end JsProof.Test262.DateFractionWrite.Boundary
