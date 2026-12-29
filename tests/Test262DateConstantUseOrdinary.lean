import Test262DateConstantUse
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateConstantUse.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateConstantUse.lexAll s | none
  let c ← DateConstantUse.parse ts
  return DateConstantUse.check c

theorem previous_and_next : checked r#"var prior=new Date(date_1999_end); assert.sameValue(typeof prior, "object"); var next=new Date(date_2000_start); assert(Date.prototype.isPrototypeOf(next));"# = some true := by kernel_rfl
theorem clip_edge : checked r#"Date.prototype.toString=Object.prototype.toString; var edge=new Date(start_of_time); assert.sameValue(edge.toString(), "[object Date]");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateConstantUse.Ordinary.previous_and_next
#print axioms JsProof.Test262.DateConstantUse.Ordinary.clip_edge

end JsProof.Test262.DateConstantUse.Ordinary
