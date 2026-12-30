import Test262RegExpReplaceCounter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReplaceCounter.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpReplaceCounter.lexAll s | none
  let c ← RegExpReplaceCounter.parse ts
  return RegExpReplaceCounter.check c

theorem twice : checked r#"var input = 'bab'; var prior = /a/g; prior.lastIndex = 8; input.replace(prior, 'c'); assert.sameValue(prior.lastIndex, 0); var next = /b/g; next.lastIndex = 7; var i = 0; input.replace(next, function(input) { assert.sameValue(next.lastIndex++, i++); return 'ok'; }); assert.sameValue(next.lastIndex, 2);"# = some true := by kernel_rfl
theorem beyond : checked r#"var input = 'β'; var prior = /a/g; prior.lastIndex = 8; input.replace(prior, 'c'); assert.sameValue(prior.lastIndex, 0); var next = /a/g; next.lastIndex = 7; var i = 2; input.replace(next, function(input) { assert.sameValue(next.lastIndex++, i++); return 'ok'; }); assert.sameValue(next.lastIndex, 0);"# = some true := by kernel_rfl
theorem fresh : checked r#"var input = 'aa'; var prior = /a/g; prior.lastIndex = 8; input.replace(prior, 'c'); assert.sameValue(prior.lastIndex, 0); var next = /a/g; next.lastIndex = 7; var i = 0; input.replace(next, function(arg) { assert.sameValue(next.lastIndex++, i++); return 'ok'; }); assert.sameValue(next.lastIndex, 2);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpReplaceCounter.Ordinary.twice
#print axioms JsProof.Test262.RegExpReplaceCounter.Ordinary.beyond
#print axioms JsProof.Test262.RegExpReplaceCounter.Ordinary.fresh

end JsProof.Test262.RegExpReplaceCounter.Ordinary
