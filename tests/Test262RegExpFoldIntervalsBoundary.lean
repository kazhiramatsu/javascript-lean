import Test262RegExpFoldIntervals
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFoldIntervals.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpFoldIntervals.lexAll s | return false
  return (RegExpFoldIntervals.parse ts).isSome

theorem excluded_descending : admitted r#"assert.sameValue(/[b-a]+/iu.exec("b"),null);"# = false := by kernel_rfl
theorem excluded_legacy : admitted r#"assert.sameValue(/[a-b]+/i.exec("c"),null);"# = false := by kernel_rfl
theorem excluded_lazy : admitted r#"assert.sameValue(/[a-b]+?/iu.exec("c"),null);"# = false := by kernel_rfl
theorem excluded_wide : admitted r#"assert.sameValue(/[a-z]+/iu.exec("1"),null);"# = false := by kernel_rfl
theorem excluded_classes : admitted r#"assert.sameValue(/[\D]+/iu.exec("4"),null);"# = false := by kernel_rfl
theorem excluded_doubled : admitted r#"assert.sameValue(/[a-b]+/iiu.exec("e"),null);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFoldIntervals.Boundary.excluded_descending
#print axioms JsProof.Test262.RegExpFoldIntervals.Boundary.excluded_legacy
#print axioms JsProof.Test262.RegExpFoldIntervals.Boundary.excluded_lazy
#print axioms JsProof.Test262.RegExpFoldIntervals.Boundary.excluded_wide
#print axioms JsProof.Test262.RegExpFoldIntervals.Boundary.excluded_classes
#print axioms JsProof.Test262.RegExpFoldIntervals.Boundary.excluded_doubled

end JsProof.Test262.RegExpFoldIntervals.Boundary
