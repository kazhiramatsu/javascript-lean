import Test262RegExpGroupArgument
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGroupArgument.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpGroupArgument.lexAll s | return false
  return (RegExpGroupArgument.parse ts).isSome

theorem excluded_wrong_formal : admitted r#"var expectValue = undefined; var got;
"b".replace(/b(.)?/g, function(hit, cap) { got = hit; })
assert.sameValue(expectValue, got)"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var expectValue = undefined; var got;
"b".replace(/b(.)?/g, function(hit, got) { got = got; })
assert.sameValue(expectValue, got)"# = false := by kernel_rfl
theorem excluded_flat : admitted r#"var expectValue = undefined; var got;
"b".replace(/b(.)?/g, function(hit, cap) { got = cap; }) assert.sameValue(expectValue, got)"# = false := by kernel_rfl
theorem excluded_global : admitted r#"var expectValue = undefined; var got;
"b".replace(/b(.)?/i, function(hit, cap) { got = cap; })
assert.sameValue(expectValue, got)"# = false := by kernel_rfl
theorem excluded_greedy : admitted r#"var expectValue = undefined; var got;
"b".replace(/b(.)??/g, function(hit, cap) { got = cap; })
assert.sameValue(expectValue, got)"# = false := by kernel_rfl
theorem excluded_renamed : admitted r#"var expectValue = undefined; var got;
"b".replace(/b(.)?/g, function(hit, cap) { got = q; })
assert.sameValue(expectValue, got)"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var expectValue = undefined; var got;
"b".replace(/b(.)?/g, function(cap, cap) { got = cap; })
assert.sameValue(expectValue, got)"# = false := by kernel_rfl
theorem excluded_aliased : admitted r#"var expectValue = undefined; var expectValue;
"b".replace(/b(.)?/g, function(hit, cap) { expectValue = cap; })
assert.sameValue(expectValue, expectValue)"# = false := by kernel_rfl
theorem excluded_no_return : admitted r#"var expectValue = undefined; var got;
"b".replace(/b(.)?/g, function(hit, cap) { got = cap; return hit; })
assert.sameValue(expectValue, got)"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var expectValue = undefined; var got;
"b".replace(/b(.)?/g, function(hit, cap) { got = cap; })
assert.sameValue(expectValue, got); got = 4;"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpGroupArgument.Boundary.excluded_wrong_formal
#print axioms JsProof.Test262.RegExpGroupArgument.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpGroupArgument.Boundary.excluded_flat
#print axioms JsProof.Test262.RegExpGroupArgument.Boundary.excluded_global
#print axioms JsProof.Test262.RegExpGroupArgument.Boundary.excluded_greedy
#print axioms JsProof.Test262.RegExpGroupArgument.Boundary.excluded_renamed
#print axioms JsProof.Test262.RegExpGroupArgument.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpGroupArgument.Boundary.excluded_aliased
#print axioms JsProof.Test262.RegExpGroupArgument.Boundary.excluded_no_return
#print axioms JsProof.Test262.RegExpGroupArgument.Boundary.excluded_trailing

end JsProof.Test262.RegExpGroupArgument.Boundary
