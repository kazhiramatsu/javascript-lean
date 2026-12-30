import Test262RegExpVarTest
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpVarTest.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpVarTest.lexAll s | return false
  return (RegExpVarTest.parse ts).isSome

theorem excluded_changed : admitted r#"var check;q=/(?=)/g;assert.sameValue(check.test("r"),true);"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"var check;check=/(?=)/g;assert.sameValue(q.test("r"),true);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var assert;assert=/(?=)/g;assert.sameValue(assert.test("r"),true);"# = false := by kernel_rfl
theorem excluded_capture : admitted r#"var check;check=/()/g;assert.sameValue(check.test("r"),true);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var check;check=/(?=a)/g;assert.sameValue(check.test("r"),true);"# = false := by kernel_rfl
theorem excluded_flags : admitted r#"var check;check=/(?=)/mm;assert.sameValue(check.test("q"),true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpVarTest.Boundary.excluded_changed
#print axioms JsProof.Test262.RegExpVarTest.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpVarTest.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpVarTest.Boundary.excluded_capture
#print axioms JsProof.Test262.RegExpVarTest.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpVarTest.Boundary.excluded_flags

end JsProof.Test262.RegExpVarTest.Boundary
