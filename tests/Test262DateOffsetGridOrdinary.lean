import Test262DateOffsetGrid
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateOffsetGrid.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateOffsetGrid.lexAll s | none
  let c ← DateOffsetGrid.parse ts
  return DateOffsetGrid.check c

theorem first_shard : checked r#"runDSTOffsetCachingTestsFraction( 1 , 8 );"# = some true := by kernel_rfl
theorem last_shard : checked r#"runDSTOffsetCachingTestsFraction(8,
 8);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateOffsetGrid.Ordinary.first_shard
#print axioms JsProof.Test262.DateOffsetGrid.Ordinary.last_shard

end JsProof.Test262.DateOffsetGrid.Ordinary
