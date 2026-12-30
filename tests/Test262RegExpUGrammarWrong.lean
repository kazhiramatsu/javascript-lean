import Test262RegExpUGrammar
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpUGrammar.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpUGrammar.lexAll s | none
  let c ← RegExpUGrammar.parse ts
  return RegExpUGrammar.check c

theorem wrong_hex : checked r#"assert.throws(SyntaxError, () => eval(`/\\x4F/u`));"# = some false := by kernel_rfl
theorem wrong_zero : checked r#"assert.throws(SyntaxError, () => eval(`/[\\0]/u`));"# = some false := by kernel_rfl
theorem wrong_dash : checked r#"assert.throws(SyntaxError, () => eval(`/[\\-]/u`));"# = some false := by kernel_rfl
theorem wrong_group : checked r#"assert.compareArray(/.D(?:F)+/u.exec("IDFF"), ["ID"]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpUGrammar.Wrong.wrong_hex
#print axioms JsProof.Test262.RegExpUGrammar.Wrong.wrong_zero
#print axioms JsProof.Test262.RegExpUGrammar.Wrong.wrong_dash
#print axioms JsProof.Test262.RegExpUGrammar.Wrong.wrong_group

end JsProof.Test262.RegExpUGrammar.Wrong
