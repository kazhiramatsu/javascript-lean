import Test262RegExpRawUnits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpRawUnits.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpRawUnits.lexAll s | none
  let c ← RegExpRawUnits.parse ts
  return RegExpRawUnits.check c

theorem split : checked r#"assert.compareArray(eval(`/[\uD83D\uDE80]/`).exec("\uD83D\uDE80"), ["\uD83D\uDE80"]);"# = some false := by kernel_rfl
theorem combined : checked r#"assert.compareArray(eval(`/\\uD83D\uDE80/u`).exec("\u{1F680}"), ["\uD83D\uDE80"]);"# = some false := by kernel_rfl
theorem last_ignored : checked r#"assert.compareArray(new RegExp("\uD83D\uDE80?", "").exec("\uD83D"), [""]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpRawUnits.Wrong.split
#print axioms JsProof.Test262.RegExpRawUnits.Wrong.combined
#print axioms JsProof.Test262.RegExpRawUnits.Wrong.last_ignored

end JsProof.Test262.RegExpRawUnits.Wrong
