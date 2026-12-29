import Test262DateConstantUse
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateConstantUse.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateConstantUse.lexAll s | none
  let c ← DateConstantUse.parse ts
  return DateConstantUse.check c

theorem bad_edge : checked r#"Date.prototype.toString=Object.prototype.toString; var edge=new Date(start_of_time); assert.sameValue(edge.toString(), "[object Object]");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateConstantUse.Wrong.bad_edge

end JsProof.Test262.DateConstantUse.Wrong
