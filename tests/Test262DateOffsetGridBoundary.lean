import Test262DateOffsetGrid
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateOffsetGrid.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateOffsetGrid.lexAll s | return false
  return (DateOffsetGrid.parse ts).isSome

theorem excluded_wrong_denominator : admitted r#"runDSTOffsetCachingTestsFraction(2,4);"# = false := by kernel_rfl
theorem excluded_leading_zero : admitted r#"runDSTOffsetCachingTestsFraction(01,8);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"runDSTOffsetCachingTestsFraction(2,8);x();"# = false := by kernel_rfl
theorem excluded_expr : admitted r#"runDSTOffsetCachingTestsFraction(1+2,8);"# = false := by kernel_rfl
theorem excluded_indirect : admitted r#"other.runDSTOffsetCachingTestsFraction(2,8);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var runDSTOffsetCachingTestsFraction;runDSTOffsetCachingTestsFraction(2,8);"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateOffsetGrid.Boundary.excluded_wrong_denominator
#print axioms JsProof.Test262.DateOffsetGrid.Boundary.excluded_leading_zero
#print axioms JsProof.Test262.DateOffsetGrid.Boundary.excluded_extra
#print axioms JsProof.Test262.DateOffsetGrid.Boundary.excluded_expr
#print axioms JsProof.Test262.DateOffsetGrid.Boundary.excluded_indirect
#print axioms JsProof.Test262.DateOffsetGrid.Boundary.excluded_shadow

end JsProof.Test262.DateOffsetGrid.Boundary
