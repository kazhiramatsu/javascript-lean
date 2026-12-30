import Test262RegExpUnicodeRows
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpUnicodeRows.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpUnicodeRows.lexAll s | none
  let c ← RegExpUnicodeRows.parse ts
  return RegExpUnicodeRows.check c

theorem wrong_pair : checked r#"assert.compareArray(/./u.exec("\uDA00\uDC04"),["\uDA00"]);"# = some false := by kernel_rfl
theorem wrong_class : checked r#"assert.sameValue(/[^]/u.exec("Z"),null);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpUnicodeRows.Wrong.wrong_pair
#print axioms JsProof.Test262.RegExpUnicodeRows.Wrong.wrong_class

end JsProof.Test262.RegExpUnicodeRows.Wrong
