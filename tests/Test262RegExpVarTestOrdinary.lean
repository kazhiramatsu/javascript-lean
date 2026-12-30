import Test262RegExpVarTest
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpVarTest.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpVarTest.lexAll s | none
  let c ← RegExpVarTest.parse ts
  return RegExpVarTest.check c

theorem end_point : checked r#"var check;check=/(?=)/y;assert.sameValue(check.test(""),true);"# = some true := by kernel_rfl
theorem negative : checked r#"var check;check=/(?!)/;assert.sameValue(check.test("zz"),false);"# = some true := by kernel_rfl
theorem surrogate : checked r#"var check;check=/(?=)/m;assert.sameValue(check.test("\ud800"),true);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpVarTest.Ordinary.end_point
#print axioms JsProof.Test262.RegExpVarTest.Ordinary.negative
#print axioms JsProof.Test262.RegExpVarTest.Ordinary.surrogate

end JsProof.Test262.RegExpVarTest.Ordinary
