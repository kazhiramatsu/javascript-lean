import Test262DateObjectIdentity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateObjectIdentity.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateObjectIdentity.lexAll s | return false
  return (DateObjectIdentity.parse ts).isSome

theorem excluded_different_constructor : admitted r#"var point=new Date(99,12); var alias=new Date(point); assert.sameValue(alias,point); assert.sameValue(alias.getFullYear(),2000,'year'); assert.sameValue(alias.getMonth(),0,'month');"# = false := by kernel_rfl
theorem excluded_different_object : admitted r#"var point=new Date(99,12); var alias=new Object(point); assert.sameValue(alias,point); assert.sameValue(alias.getFullYear(),2000,'year'); assert.sameValue(point.getMonth(),0,'month');"# = false := by kernel_rfl
theorem excluded_different_getter : admitted r#"var point=new Date(99,12); var alias=new Object(point); assert.sameValue(alias,point); assert.sameValue(alias.getFullYear(),2000,'year'); assert.sameValue(alias.getUTCMonth(),0,'month');"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateObjectIdentity.Boundary.excluded_different_constructor
#print axioms JsProof.Test262.DateObjectIdentity.Boundary.excluded_different_object
#print axioms JsProof.Test262.DateObjectIdentity.Boundary.excluded_different_getter

end JsProof.Test262.DateObjectIdentity.Boundary
