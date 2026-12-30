import Test262StringLookahead
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLookahead.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringLookahead.lexAll s | return false
  return (StringLookahead.parse ts).isSome

theorem excluded_flags : admitted r#"var rx=/(?=c)/gy;var out="ccc".match(rx);assert.sameValue(out.length,3);"# = false := by kernel_rfl
theorem excluded_local : admitted r#"var rx=/(?=c)/;var out="ccc".match(rx);assert.sameValue(out.length,3);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var rx=/(?=c)/g;var rx="ccc".match(rx);assert.sameValue(out.length,3);"# = false := by kernel_rfl
theorem excluded_ignored : admitted r#"var rx=/(?=c)/g;var out="ccc".match(out);assert.sameValue(out.length,3);"# = false := by kernel_rfl
theorem excluded_element : admitted r#"var rx=/(?=c)/g;var out="ccc".match(rx);assert.sameValue(out[0],3);"# = false := by kernel_rfl
theorem excluded_mutate : admitted r#"var rx=/(?=c)/g;var out="ccc".match(rx);assert.sameValue(out.length,3);rx.lastIndex=5;"# = false := by kernel_rfl
theorem excluded_quantifier : admitted r#"var rx=/(?=c+)/g;var out="ccc".match(rx);assert.sameValue(out.length,3);"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringLookahead.Boundary.excluded_flags
#print axioms JsProof.Test262.StringLookahead.Boundary.excluded_local
#print axioms JsProof.Test262.StringLookahead.Boundary.excluded_alias
#print axioms JsProof.Test262.StringLookahead.Boundary.excluded_ignored
#print axioms JsProof.Test262.StringLookahead.Boundary.excluded_element
#print axioms JsProof.Test262.StringLookahead.Boundary.excluded_mutate
#print axioms JsProof.Test262.StringLookahead.Boundary.excluded_quantifier

end JsProof.Test262.StringLookahead.Boundary
