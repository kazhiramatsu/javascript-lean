import Test262RegExpUnitEscape
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpUnitEscape.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpUnitEscape.lexAll s | return false
  return (RegExpUnitEscape.parse ts).isSome

theorem excluded_no_errors : admitted r#"assert.compareArray(/\uD834\uDD1E+/u.exec("\u{1D11E}\u{1D11E}"), ["\u{1D11E}\u{1D11E}"]);"# = false := by kernel_rfl
theorem excluded_no_match : admitted r#"assert.throws(SyntaxError, () => eval(`/[\\u]/u`));"# = false := by kernel_rfl
theorem excluded_bad_introducer : admitted r#"assert.compareArray(/\uD834\uDD1E+/u.exec("\u{1D11E}\u{1D11E}"), ["\u{1D11E}\u{1D11E}"]);
assert.throws(SyntaxError, () => eval(`/[\\x0]/u`));"# = false := by kernel_rfl
theorem excluded_braces : admitted r#"assert.compareArray(/\uD834\uDD1E+/u.exec("\u{1D11E}\u{1D11E}"), ["\u{1D11E}\u{1D11E}"]);
assert.throws(SyntaxError, () => eval(`/[\\u{2}]/u`));"# = false := by kernel_rfl
theorem excluded_too_long : admitted r#"assert.compareArray(/\uD834\uDD1E+/u.exec("\u{1D11E}\u{1D11E}"), ["\u{1D11E}\u{1D11E}"]);
assert.throws(SyntaxError, () => eval(`/[\\u0HFFF]/u`));"# = false := by kernel_rfl
theorem excluded_bracket : admitted r#"assert.compareArray(/\uD834\uDD1E+/u.exec("\u{1D11E}\u{1D11E}"), ["\u{1D11E}\u{1D11E}"]);
assert.throws(SyntaxError, () => eval(`/[\\u0/u`));"# = false := by kernel_rfl
theorem excluded_after : admitted r#"assert.compareArray(/\uD834\uDD1E+/u.exec("\u{1D11E}\u{1D11E}"), ["\u{1D11E}\u{1D11E}"]);
assert.throws(SyntaxError, () => eval(`/[\\u1]/u`));
assert.compareArray(/[\uD834\uDD1E]/.exec("\u{1D11E}"), ["\uD834"]);"# = false := by kernel_rfl
theorem excluded_uncovered : admitted r#"assert.compareArray(/\uD834\uDD1E+/u.exec("\u{1D11E}\u{1D11E}"), ["\u{1D11E}\u{1D11E}"]);
assert.throws(SyntaxError, () => eval(`/\\uGH01\\u0/u`));"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpUnitEscape.Boundary.excluded_no_errors
#print axioms JsProof.Test262.RegExpUnitEscape.Boundary.excluded_no_match
#print axioms JsProof.Test262.RegExpUnitEscape.Boundary.excluded_bad_introducer
#print axioms JsProof.Test262.RegExpUnitEscape.Boundary.excluded_braces
#print axioms JsProof.Test262.RegExpUnitEscape.Boundary.excluded_too_long
#print axioms JsProof.Test262.RegExpUnitEscape.Boundary.excluded_bracket
#print axioms JsProof.Test262.RegExpUnitEscape.Boundary.excluded_after
#print axioms JsProof.Test262.RegExpUnitEscape.Boundary.excluded_uncovered

end JsProof.Test262.RegExpUnitEscape.Boundary
