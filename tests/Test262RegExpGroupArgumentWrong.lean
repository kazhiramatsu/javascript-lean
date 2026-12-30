import Test262RegExpGroupArgument
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGroupArgument.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpGroupArgument.lexAll s | none
  let c ← RegExpGroupArgument.parse ts
  return RegExpGroupArgument.check c

theorem stringified : checked r#"var expectValue = "undefined"; var got;
"p".replace(/p(.)?/g, function(hit, cap) { got = cap; })
assert.sameValue(expectValue, got)"# = some false := by kernel_rfl
theorem lost_group : checked r#"var expectValue = undefined; var got;
"pQ".replace(/p(.)?/g, function(hit, cap) { got = cap; })
assert.sameValue(expectValue, got)"# = some false := by kernel_rfl
theorem wrong_position : checked r#"var expectValue = "1"; var got;
"13".replace(/1(.)?/g, function(hit, cap) { got = cap; }); assert.sameValue(expectValue, got);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpGroupArgument.Wrong.stringified
#print axioms JsProof.Test262.RegExpGroupArgument.Wrong.lost_group
#print axioms JsProof.Test262.RegExpGroupArgument.Wrong.wrong_position

end JsProof.Test262.RegExpGroupArgument.Wrong
