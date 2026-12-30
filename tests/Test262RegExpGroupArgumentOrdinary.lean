import Test262RegExpGroupArgument
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpGroupArgument.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpGroupArgument.lexAll s | none
  let c ← RegExpGroupArgument.parse ts
  return RegExpGroupArgument.check c

theorem absent_group : checked r#"var expectValue = undefined; var got;
"b".replace(/b(.)?/g, function(hit, cap) { got = cap; })
assert.sameValue(expectValue, got)"# = some true := by kernel_rfl
theorem present_group : checked r#"var expectValue = "z"; var got;
"kz".replace(/k(.)?/g, function(hit, cap) { got = cap; }); assert.sameValue(expectValue, got);"# = some true := by kernel_rfl
theorem newline : checked r#"var expectValue = undefined; var got;
"Q\n".replace(/Q(.)?/g, function(hit, cap) { got = cap; })
assert.sameValue(expectValue, got)"# = some true := by kernel_rfl
theorem offset : checked r#"var expectValue = "x"; var got;
"Xax".replace(/a(.)?/g, function(hit, cap) { got = cap; })
assert.sameValue(expectValue, got)"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpGroupArgument.Ordinary.absent_group
#print axioms JsProof.Test262.RegExpGroupArgument.Ordinary.present_group
#print axioms JsProof.Test262.RegExpGroupArgument.Ordinary.newline
#print axioms JsProof.Test262.RegExpGroupArgument.Ordinary.offset

end JsProof.Test262.RegExpGroupArgument.Ordinary
