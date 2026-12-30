import Test262RegExpBufferTable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpBufferFinal.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpBufferTable.lexAll s | return false
  return (RegExpBufferTable.parse ts).isSome

theorem excluded_expected_leak : admitted r#"assert.sameValue(/\Z/v.test("q"),expected(),"read");"# = false := by kernel_rfl
theorem excluded_dynamic : admitted r#"assert(new RegExp(rx,"u").test("q"),"external");"# = false := by kernel_rfl
theorem excluded_altered : admitted r#"assert.sameValue(/\Z/v.exec("a")[1],"a","slot");"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpBufferFinal.Boundary.excluded_expected_leak
#print axioms JsProof.Test262.RegExpBufferFinal.Boundary.excluded_dynamic
#print axioms JsProof.Test262.RegExpBufferFinal.Boundary.excluded_altered

end JsProof.Test262.RegExpBufferFinal.Boundary
