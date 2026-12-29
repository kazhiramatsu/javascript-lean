import Test262JSONRawWrite
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.JSONRawWrite.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := JSONRawWrite.lexAll s | return false
  return (JSONRawWrite.parse ts).isSome

theorem excluded_computed : admitted r#"assert.sameValue(JSON.stringify({[x]:JSON.rawJSON(1)}),"{}");"# = false := by kernel_rfl
theorem excluded_reserved : admitted r#"assert.sameValue(JSON.stringify({__proto__:JSON.rawJSON(1)}),"{}");"# = false := by kernel_rfl
theorem excluded_elisions : admitted r#"assert.sameValue(JSON.stringify([,,JSON.rawJSON(2)]),"[]");"# = false := by kernel_rfl
theorem excluded_operator : admitted r#"assert.sameValue(JSON.stringify({/:JSON.rawJSON(3)}),"{}");"# = false := by kernel_rfl
theorem excluded_gaps : admitted r#"assert.sameValue(JSON.stringify(JSON.rawJSON(1 e 2)),"100");"# = false := by kernel_rfl
theorem excluded_nested : admitted r#"assert.sameValue(JSON.stringify(JSON.rawJSON(JSON.rawJSON(1))),"1");"# = false := by kernel_rfl

#print axioms JsProof.Test262.JSONRawWrite.Boundary.excluded_computed
#print axioms JsProof.Test262.JSONRawWrite.Boundary.excluded_reserved
#print axioms JsProof.Test262.JSONRawWrite.Boundary.excluded_elisions
#print axioms JsProof.Test262.JSONRawWrite.Boundary.excluded_operator
#print axioms JsProof.Test262.JSONRawWrite.Boundary.excluded_gaps
#print axioms JsProof.Test262.JSONRawWrite.Boundary.excluded_nested

end JsProof.Test262.JSONRawWrite.Boundary
