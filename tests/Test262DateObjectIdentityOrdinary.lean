import Test262DateObjectIdentity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateObjectIdentity.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateObjectIdentity.lexAll s | none
  let c ← DateObjectIdentity.parse ts
  return DateObjectIdentity.check c

theorem overflow : checked r#"var point=new Date(99,12); var alias=new Object(point); assert.sameValue(alias,point); assert.sameValue(alias.getFullYear(),2000,'year'); assert.sameValue(alias.getMonth(),0,'month');"# = some true := by kernel_rfl
theorem ordinary : checked r#"var point=new Date(2036,1); var alias=new Object(point); assert.sameValue(alias,point); assert.sameValue(alias.getFullYear(),2036,'year'); assert.sameValue(alias.getMonth(),1,'month');"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateObjectIdentity.Ordinary.overflow
#print axioms JsProof.Test262.DateObjectIdentity.Ordinary.ordinary

end JsProof.Test262.DateObjectIdentity.Ordinary
