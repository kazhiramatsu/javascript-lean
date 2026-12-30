import Test262StringLookahead
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLookahead.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringLookahead.lexAll s | none
  let c ← StringLookahead.parse ts
  return StringLookahead.check c

theorem separated : checked r#"var rx=/(?=m)/g;var out="abcdefmabcdefghmzzzzzz".match(rx);assert.sameValue(out.length,2);"# = some true := by kernel_rfl
theorem adjacent : checked r#"var rx=/(?=a)/g;var out="aaa".match(rx);assert.sameValue(out.length,3);"# = some true := by kernel_rfl
theorem at_end : checked r#"var rx=/(?!a)/g;var out="a".match(rx);assert.sameValue(out.length,1);"# = some true := by kernel_rfl
theorem empty_input : checked r#"var rx=/(?!b)/g;var out="".match(rx);assert.sameValue(out.length,1);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringLookahead.Ordinary.separated
#print axioms JsProof.Test262.StringLookahead.Ordinary.adjacent
#print axioms JsProof.Test262.StringLookahead.Ordinary.at_end
#print axioms JsProof.Test262.StringLookahead.Ordinary.empty_input

end JsProof.Test262.StringLookahead.Ordinary
