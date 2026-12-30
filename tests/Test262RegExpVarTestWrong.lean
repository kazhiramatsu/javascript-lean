import Test262RegExpVarTest
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpVarTest.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpVarTest.lexAll s | none
  let c ← RegExpVarTest.parse ts
  return RegExpVarTest.check c

theorem consumes : checked r#"var check;check=/(?=)/g;assert.sameValue(check.test(""),false);"# = some false := by kernel_rfl
theorem negativeAssertion : checked r#"var check;check=/(?!)/g;assert.sameValue(check.test("A"),true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpVarTest.Wrong.consumes
#print axioms JsProof.Test262.RegExpVarTest.Wrong.negativeAssertion

end JsProof.Test262.RegExpVarTest.Wrong
