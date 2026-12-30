import Test262RegExpReplaceCounter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReplaceCounter.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpReplaceCounter.lexAll s | none
  let c ← RegExpReplaceCounter.parse ts
  return RegExpReplaceCounter.check c

theorem miscount : checked r#"var input = 'b'; var prior = /a/g; prior.lastIndex = 8; input.replace(prior, 'c'); assert.sameValue(prior.lastIndex, 0); var next = /b/g; next.lastIndex = 7; var i = 1; input.replace(next, function(input) { assert.sameValue(next.lastIndex++, i++); return 'ok'; }); assert.sameValue(next.lastIndex, 1);"# = some false := by kernel_rfl
theorem retained : checked r#"var input = 'b'; var prior = /a/g; prior.lastIndex = 8; input.replace(prior, 'c'); assert.sameValue(prior.lastIndex, 0); var next = /b/g; next.lastIndex = 7; var i = 0; input.replace(next, function(input) { assert.sameValue(next.lastIndex++, i++); return 'ok'; }); assert.sameValue(next.lastIndex, 0);"# = some false := by kernel_rfl
theorem previous : checked r#"var input = 'b'; var prior = /a/g; prior.lastIndex = 8; input.replace(prior, 'c'); assert.sameValue(prior.lastIndex, 8); var next = /b/g; next.lastIndex = 7; var i = 0; input.replace(next, function(input) { assert.sameValue(next.lastIndex++, i++); return 'ok'; }); assert.sameValue(next.lastIndex, 1);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpReplaceCounter.Wrong.miscount
#print axioms JsProof.Test262.RegExpReplaceCounter.Wrong.retained
#print axioms JsProof.Test262.RegExpReplaceCounter.Wrong.previous

end JsProof.Test262.RegExpReplaceCounter.Wrong
