import Test262RegExpUnitEscape
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpUnitEscape.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpUnitEscape.lexAll s | none
  let c ← RegExpUnitEscape.parse ts
  return RegExpUnitEscape.check c

theorem valid_payload : checked r#"assert.compareArray(/\uD834\uDD1E+/u.exec("\u{1D11E}\u{1D11E}"), ["\u{1D11E}\u{1D11E}"]);
assert.throws(SyntaxError, () => eval(`/[\\u014D]/u`));"# = some false := by kernel_rfl
theorem valid_trail : checked r#"assert.compareArray(/[\uD834\uDD1E]/.exec("\u{1D11E}"), ["\uD834"]);
assert.throws(SyntaxError, () => eval(`/\\uD834\\uDD1E/u`));"# = some false := by kernel_rfl
theorem bad_match : checked r#"assert.compareArray(/\uD834\uDD1E+/u.exec("\u{1D11E}\u{1D11E}"), ["\u{1D11E}"]);
assert.throws(SyntaxError, () => eval(`/[\\u007]/u`));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpUnitEscape.Wrong.valid_payload
#print axioms JsProof.Test262.RegExpUnitEscape.Wrong.valid_trail
#print axioms JsProof.Test262.RegExpUnitEscape.Wrong.bad_match

end JsProof.Test262.RegExpUnitEscape.Wrong
