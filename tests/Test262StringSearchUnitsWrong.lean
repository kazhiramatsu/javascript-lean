import Test262StringSearchUnits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSearchUnits.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringSearchUnits.lexAll s | none
  let c ← StringSearchUnits.parse ts
  return StringSearchUnits.check c

theorem low_only : checked r#"assert.sameValue("dC".indexOf("dŃ"),0);"# = some false := by kernel_rfl
theorem point_index : checked r#"assert.sameValue("𝄞x".indexOf("x"),1);"# = some false := by kernel_rfl
theorem normalized : checked r#"assert.sameValue("e\u0301".indexOf("é"),0);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringSearchUnits.Wrong.low_only
#print axioms JsProof.Test262.StringSearchUnits.Wrong.point_index
#print axioms JsProof.Test262.StringSearchUnits.Wrong.normalized

end JsProof.Test262.StringSearchUnits.Wrong
