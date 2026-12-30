import Test262RegExpUnitEscape
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpUnitEscape.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpUnitEscape.lexAll s | none
  let c ← RegExpUnitEscape.parse ts
  return RegExpUnitEscape.check c

theorem fixed_pair : checked r#"assert.compareArray(/\uD834\uDD1E+/u.exec("\u{1D11E}\u{1D11E}"), ["\u{1D11E}\u{1D11E}"]);
assert.throws(SyntaxError, () => eval(`/[\\u11]/u`));"# = some true := by kernel_rfl
theorem one_unit : checked r#"assert.compareArray(/[\uD834\uDD1E]/.exec("\u{1D11E}"), ["\uD834"]);
assert.throws(SyntaxError, () => eval(`/\\uD834\\u0.X0/u`));"# = some true := by kernel_rfl
theorem constructed : checked r#"assert.compareArray(new RegExp("\\uD834\\uDD1E?", "u").exec("\uD834"), [""]);
assert.throws(SyntaxError, () => eval(`/\\uF/u`));"# = some true := by kernel_rfl
theorem two_errors : checked r#"assert.compareArray(/[\uD834\uDD1E]/.exec("\u{1D11E}"), ["\uD834"]);
assert.compareArray(/\uD834\uDD1E+/u.exec("\u{1D11E}\u{1D11E}"), ["\u{1D11E}\u{1D11E}"]);
assert.throws(SyntaxError, () => eval(`/[\\u]/u`));
assert.throws(SyntaxError, () => eval(`/[\\uD834\\u100K]/u`));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpUnitEscape.Ordinary.fixed_pair
#print axioms JsProof.Test262.RegExpUnitEscape.Ordinary.one_unit
#print axioms JsProof.Test262.RegExpUnitEscape.Ordinary.constructed
#print axioms JsProof.Test262.RegExpUnitEscape.Ordinary.two_errors

end JsProof.Test262.RegExpUnitEscape.Ordinary
