import Test262RegExpFoldEdge
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFoldEdge.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFoldEdge.lexAll s | none
  let c ← RegExpFoldEdge.parse ts
  return RegExpFoldEdge.check c

theorem separator : checked r#"assert.sameValue(/(_\b_)/iu.test("__"),true);"# = some false := by kernel_rfl
theorem zero : checked r#"assert.sameValue(/(c\Bd)+/iu.test(""),true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFoldEdge.Wrong.separator
#print axioms JsProof.Test262.RegExpFoldEdge.Wrong.zero

end JsProof.Test262.RegExpFoldEdge.Wrong
