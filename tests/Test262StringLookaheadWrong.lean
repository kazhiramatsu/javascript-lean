import Test262StringLookahead
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLookahead.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringLookahead.lexAll s | none
  let c ← StringLookahead.parse ts
  return StringLookahead.check c

theorem skipped : checked r#"var rx=/(?=a)/g;var out="aa".match(rx);assert.sameValue(out.length,1);"# = some false := by kernel_rfl
theorem count_end : checked r#"var rx=/(?!b)/g;var out="ca".match(rx);assert.sameValue(out.length,2);"# = some false := by kernel_rfl
theorem too_many : checked r#"var rx=/(?=c)/g;var out="abc".match(rx);assert.sameValue(out.length,3);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringLookahead.Wrong.skipped
#print axioms JsProof.Test262.StringLookahead.Wrong.count_end
#print axioms JsProof.Test262.StringLookahead.Wrong.too_many

end JsProof.Test262.StringLookahead.Wrong
