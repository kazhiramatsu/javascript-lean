import Test262StringBraced
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringBraced.Wrong

private def checked (s : String) : Option Bool := do
  let .execute cmd ← line s | none
  return accepts cmd

theorem wrong_unpaired : checked r#"assert.sameValue("\u{d901}", String.fromCodePoint(0xFFFD));"# = some false := by kernel_rfl
theorem wrong_pair : checked r#"assert.sameValue("\u{10100}", String.fromCodePoint(0x100));"# = some false := by kernel_rfl
theorem wrong_back : checked r#"assert.sameValue(`\u{1bc}${""}`, String.fromCodePoint(0x1BD));"# = some false := by kernel_rfl
theorem wrong_front : checked r#"assert.sameValue(`${""}\u{000123}`, String.fromCodePoint(0x124));"# = some false := by kernel_rfl
theorem wrong_identity : checked r#"assert.sameValue("\U{Ab}", "U{ab}");"# = some false := by kernel_rfl
theorem wrong_leading : checked r#"assert.sameValue('\u{000000001A11B}', String.fromCodePoint(0x1a11C));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringBraced.Wrong.wrong_unpaired
#print axioms JsProof.Test262.StringBraced.Wrong.wrong_pair
#print axioms JsProof.Test262.StringBraced.Wrong.wrong_back
#print axioms JsProof.Test262.StringBraced.Wrong.wrong_front
#print axioms JsProof.Test262.StringBraced.Wrong.wrong_identity
#print axioms JsProof.Test262.StringBraced.Wrong.wrong_leading

end JsProof.Test262.StringBraced.Wrong
