import Test262RegExpRawUnits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpRawUnits.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpRawUnits.lexAll s | none
  let c ← RegExpRawUnits.parse ts
  return RegExpRawUnits.check c

theorem rocket : checked r#"assert.compareArray(eval(`/[\uD83D\uDE80]/u`).exec("\u{1F680}"), ["\u{1F680}"]);
assert.compareArray(eval(`/[\uD83D\uDE80]/`).exec("\u{1F680}"), ["\uD83D"]);"# = some true := by kernel_rfl
theorem mixed_pair : checked r#"assert.sameValue(eval(`/\\uD83D\uDE80/u`).exec("\u{1F680}"), null);
assert.compareArray(eval(`/\uD83D\\uDE80/`).exec("\u{1F680}"), ["\u{1F680}"]);"# = some true := by kernel_rfl
theorem last_optional : checked r#"assert.compareArray(new RegExp("\uD83D\uDE80?", "u").exec("\uD83D"), [""]);
assert.compareArray(new RegExp("\uD83D\uDE80?", "").exec("\uD83D"), ["\uD83D"]);"# = some true := by kernel_rfl
theorem direct_lit : checked r#"assert.compareArray(/\uD83D\uDE80?/u.exec("\u{1F680}"), ["\uD83D\uDE80"]);"# = some true := by kernel_rfl
theorem cc_mixed : checked r#"assert.sameValue(new RegExp("[\\uD83D\uDE80]", "u").exec("\u{1F680}"), null);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpRawUnits.Ordinary.rocket
#print axioms JsProof.Test262.RegExpRawUnits.Ordinary.mixed_pair
#print axioms JsProof.Test262.RegExpRawUnits.Ordinary.last_optional
#print axioms JsProof.Test262.RegExpRawUnits.Ordinary.direct_lit
#print axioms JsProof.Test262.RegExpRawUnits.Ordinary.cc_mixed

end JsProof.Test262.RegExpRawUnits.Ordinary
