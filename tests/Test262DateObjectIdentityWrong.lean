import Test262DateObjectIdentity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateObjectIdentity.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateObjectIdentity.lexAll s | none
  let c ← DateObjectIdentity.parse ts
  return DateObjectIdentity.check c

theorem bad_year : checked r#"var point=new Date(99,12); var alias=new Object(point); assert.sameValue(alias,point); assert.sameValue(alias.getFullYear(),100,'year'); assert.sameValue(alias.getMonth(),0,'month');"# = some false := by kernel_rfl
theorem bad_month : checked r#"var point=new Date(99,12); var alias=new Object(point); assert.sameValue(alias,point); assert.sameValue(alias.getFullYear(),2000,'year'); assert.sameValue(alias.getMonth(),12,'month');"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateObjectIdentity.Wrong.bad_year
#print axioms JsProof.Test262.DateObjectIdentity.Wrong.bad_month

end JsProof.Test262.DateObjectIdentity.Wrong
