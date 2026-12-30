import Test262RegExpReplaceCounter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReplaceCounter.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpReplaceCounter.lexAll s | return false
  return (RegExpReplaceCounter.parse ts).isSome

theorem excluded_line : admitted r#"var input = 'bab'; var prior = /a/g; prior.lastIndex = 8; input.replace(prior, 'c'); assert.sameValue(prior.lastIndex, 0); var next = /b/g; next.lastIndex = 7; var i = 0; input.replace(next, function(input) { assert.sameValue(next.lastIndex
++, i++); return 'ok'; }); assert.sameValue(next.lastIndex, 2);"# = false := by kernel_rfl
theorem excluded_question : admitted r#"var input = 'bab'; var prior = /a/g; prior.lastIndex = 8; input.replace(prior, 'c'); assert.sameValue(prior.lastIndex, 0); var next = /b/g; next.lastIndex = 7; var i = 0; input.replace(next, function(input) { assert.sameValue(next.lastIndex++, i?); return 'ok'; }); assert.sameValue(next.lastIndex, 2);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var input = 'bab'; var prior = /a/g; prior.lastIndex = 8; input.replace(prior, 'c'); assert.sameValue(prior.lastIndex, 0); var next = /b/g; next.lastIndex = 7; var i = 0; input.replace(next, function(i) { assert.sameValue(next.lastIndex++, i++); return 'ok'; }); assert.sameValue(next.lastIndex, 2);"# = false := by kernel_rfl
theorem excluded_capture : admitted r#"var input = 'bab'; var prior = /a/g; prior.lastIndex = 8; input.replace(prior, 'c'); assert.sameValue(prior.lastIndex, 0); var next = /b/g; next.lastIndex = 7; var i = 0; input.replace(next, function(next) { assert.sameValue(next.lastIndex++, i++); return 'ok'; }); assert.sameValue(next.lastIndex, 2);"# = false := by kernel_rfl
theorem excluded_foreign : admitted r#"var input = 'bab'; var prior = /a/g; prior.lastIndex = 8; input.replace(prior, 'c'); assert.sameValue(prior.lastIndex, 0); var next = /b/g; next.lastIndex = 7; var i = 0; input.replace(next, function(input) { assert.sameValue(prior.lastIndex++, i++); return 'ok'; }); assert.sameValue(next.lastIndex, 2);"# = false := by kernel_rfl
theorem excluded_returned : admitted r#"var input = 'bab'; var prior = /a/g; prior.lastIndex = 8; input.replace(prior, 'c'); assert.sameValue(prior.lastIndex, 0); var next = /b/g; next.lastIndex = 7; var i = 0; input.replace(next, function(input) { assert.sameValue(next.lastIndex++, i++); return
'ok'; }); assert.sameValue(next.lastIndex, 2);"# = false := by kernel_rfl
theorem excluded_spaced : admitted r#"var input = 'bab'; var prior = /a/g; prior.lastIndex = 8; input.replace(prior, 'c'); assert.sameValue(prior.lastIndex, 0); var next = /b/g; next.lastIndex = 7; var i = 0; input.replace(next, function(input) { assert.sameValue(next.lastIndex++, i+ +); return 'ok'; }); assert.sameValue(next.lastIndex, 2);"# = false := by kernel_rfl
theorem excluded_prefix_change : admitted r#"var input = 'bab'; var prior = /a/g; prior.lastIndex = 8; input.replace(prior, 'c'); assert.sameValue(prior.lastIndex, 0); var next = /b/g; next.lastIndex = 7; var i = 0; input.replace(next, function(input) { assert.sameValue(next.lastIndex++, ++i); return 'ok'; }); assert.sameValue(next.lastIndex, 2);"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpReplaceCounter.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpReplaceCounter.Boundary.excluded_question
#print axioms JsProof.Test262.RegExpReplaceCounter.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpReplaceCounter.Boundary.excluded_capture
#print axioms JsProof.Test262.RegExpReplaceCounter.Boundary.excluded_foreign
#print axioms JsProof.Test262.RegExpReplaceCounter.Boundary.excluded_returned
#print axioms JsProof.Test262.RegExpReplaceCounter.Boundary.excluded_spaced
#print axioms JsProof.Test262.RegExpReplaceCounter.Boundary.excluded_prefix_change

end JsProof.Test262.RegExpReplaceCounter.Boundary
