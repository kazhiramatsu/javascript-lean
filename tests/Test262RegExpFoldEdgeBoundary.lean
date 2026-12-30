import Test262RegExpFoldEdge
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFoldEdge.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpFoldEdge.lexAll s | return false
  return (RegExpFoldEdge.parse ts).isSome

theorem excluded_modified : admitted r#"assert.sameValue(/(?i:\b)/u.test("a"),true);"# = false := by kernel_rfl
theorem excluded_anchor : admitted r#"assert.sameValue(/(^a)+/u.test("a"),true);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var assert = 1; var msg = ""; assert.sameValue(/\b/iu.test("a"),true);"# = false := by kernel_rfl
theorem excluded_whole : admitted r#"assert.sameValue(/a\b/u.test("a"),true); print("result");"# = false := by kernel_rfl
theorem excluded_unsupported : admitted r#"assert.sameValue(/\b/iu.test("\u00e4"),false);"# = false := by kernel_rfl
theorem excluded_suffix : admitted r#"assert.sameValue(/(a\B?)+/iu.test("a"),true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFoldEdge.Boundary.excluded_modified
#print axioms JsProof.Test262.RegExpFoldEdge.Boundary.excluded_anchor
#print axioms JsProof.Test262.RegExpFoldEdge.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpFoldEdge.Boundary.excluded_whole
#print axioms JsProof.Test262.RegExpFoldEdge.Boundary.excluded_unsupported
#print axioms JsProof.Test262.RegExpFoldEdge.Boundary.excluded_suffix

end JsProof.Test262.RegExpFoldEdge.Boundary
