import Test262RegExpTestCursor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpTestCursor.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpTestCursor.lexAll s | none
  let c ← RegExpTestCursor.parse ts
  return RegExpTestCursor.check c

theorem ignored : checked r#"var rx=/.*(q|)/g;rx.test("MN");assert.sameValue(rx.lastIndex,0);"# = some false := by kernel_rfl
theorem wrong_start : checked r#"var rx=/d/y;rx.test("xd");assert.sameValue(rx.lastIndex,2);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpTestCursor.Wrong.ignored
#print axioms JsProof.Test262.RegExpTestCursor.Wrong.wrong_start

end JsProof.Test262.RegExpTestCursor.Wrong
