import Test262RegExpTestCursor
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpTestCursor.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpTestCursor.lexAll s | none
  let c ← RegExpTestCursor.parse ts
  return RegExpTestCursor.check c

theorem tails : checked r#"var rx=/.*h?/g;rx.test("pqr");assert.sameValue(rx.lastIndex,3);rx=/.*(b|)/y;rx.test("ab");assert.sameValue(rx.lastIndex,2);rx=/.*()/g;rx.test("q");assert.sameValue(rx.lastIndex,1);rx=/.*h*/gy;rx.test("");assert.sameValue(rx.lastIndex,0);"# = some true := by kernel_rfl
theorem failure : checked r#"var rx=/.*z/g;rx.test("qu");assert.sameValue(rx.lastIndex,0);"# = some true := by kernel_rfl
theorem empty_match : checked r#"var rx=/.*?/g;rx.test("hey");assert.sameValue(rx.lastIndex,0);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpTestCursor.Ordinary.tails
#print axioms JsProof.Test262.RegExpTestCursor.Ordinary.failure
#print axioms JsProof.Test262.RegExpTestCursor.Ordinary.empty_match

end JsProof.Test262.RegExpTestCursor.Ordinary
