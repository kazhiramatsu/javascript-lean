import Test262StringBraced
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringBraced.Ordinary

private def checked (s : String) : Option Bool := do
  let .execute cmd ← line s | none
  return accepts cmd

theorem unpaired : checked r#"assert.sameValue("\u{d901}", String.fromCodePoint(0xD901));"# = some true := by kernel_rfl
theorem pair_code : checked r#"assert.sameValue("\u{10100}", String.fromCodePoint(0x10100));"# = some true := by kernel_rfl
theorem back : checked r#"assert.sameValue(`\u{1bc}${""}`, String.fromCodePoint(0x1BC));"# = some true := by kernel_rfl
theorem front : checked r#"assert.sameValue(`${""}\u{000123}`, String.fromCodePoint(0x123));"# = some true := by kernel_rfl
theorem identity : checked r#"assert.sameValue("\U{Ab}", "U{Ab}");"# = some true := by kernel_rfl
theorem leading : checked r#"assert.sameValue('\u{000000001A11B}', String.fromCodePoint(0x1a11B));"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringBraced.Ordinary.unpaired
#print axioms JsProof.Test262.StringBraced.Ordinary.pair_code
#print axioms JsProof.Test262.StringBraced.Ordinary.back
#print axioms JsProof.Test262.StringBraced.Ordinary.front
#print axioms JsProof.Test262.StringBraced.Ordinary.identity
#print axioms JsProof.Test262.StringBraced.Ordinary.leading

end JsProof.Test262.StringBraced.Ordinary
