import Test262RegExpCaseProbe
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCaseProbe.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCaseProbe.lexAll s | none
  let c ← RegExpCaseProbe.parse ts
  return RegExpCaseProbe.check c

theorem lost : checked r#"assert.sameValue(/(\u03a3)/i.test("\u03c3"),false);"# = some false := by kernel_rfl
theorem expands : checked r#"assert.sameValue(/\xdf/i.test("S"),true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCaseProbe.Wrong.lost
#print axioms JsProof.Test262.RegExpCaseProbe.Wrong.expands

end JsProof.Test262.RegExpCaseProbe.Wrong
