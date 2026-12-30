import Test262RegExpFoldEdge
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFoldEdge.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFoldEdge.lexAll s | none
  let c ← RegExpFoldEdge.parse ts
  return RegExpFoldEdge.check c

theorem edges : checked r#"var n = 524; var note = "edge"; assert.sameValue(/\b/iu.test("\u212A!"),true); assert.sameValue(/\b/i.test("\u212A!"),false);"# = some true := by kernel_rfl
theorem many : checked r#"assert.sameValue(/(x\B\u017F)+/ui.test("xxsXS"),true); assert.sameValue(/(\u212A\Bz)/iu.test("k!"),false);"# = some true := by kernel_rfl
theorem blank : checked r#"assert.sameValue(/\B/u.test(""),true); assert.sameValue(/\b/.test(""),false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpFoldEdge.Ordinary.edges
#print axioms JsProof.Test262.RegExpFoldEdge.Ordinary.many
#print axioms JsProof.Test262.RegExpFoldEdge.Ordinary.blank

end JsProof.Test262.RegExpFoldEdge.Ordinary
