import Test262DateOffsetGrid
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateOffsetGrid.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateOffsetGrid.lexAll s | none
  let c ← DateOffsetGrid.parse ts
  return DateOffsetGrid.check c

theorem bad_zero : checked r#"runDSTOffsetCachingTestsFraction(0,8);"# = some false := by kernel_rfl
theorem past_end : checked r#"runDSTOffsetCachingTestsFraction(9,8);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateOffsetGrid.Wrong.bad_zero
#print axioms JsProof.Test262.DateOffsetGrid.Wrong.past_end

end JsProof.Test262.DateOffsetGrid.Wrong
