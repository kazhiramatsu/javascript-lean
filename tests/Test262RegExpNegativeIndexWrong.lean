import Test262RegExpNegativeIndex
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNegativeIndex.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpNegativeIndex.lexAll s | none
  let c ← RegExpNegativeIndex.parse ts
  return RegExpNegativeIndex.check c

theorem old_cursor : checked r#"var pattern=/mn/gi; var string='0MNz'; var indices=[ -Math.pow(2,32)*2,-Math.pow(2,32),-(Math.pow(2,32)+1),-Math.pow(2,40),]; for(var index of indices){ pattern.lastIndex=index;var result=pattern.exec(string); assert.sameValue(result.index,1);assert.sameValue(result.length,1); assert.sameValue(result[0],'MN');assert.sameValue(pattern.lastIndex,1); }"# = some false := by kernel_rfl
theorem original_subject : checked r#"var pattern=/mn/gi; var string='0MNz'; var indices=[ -Math.pow(2,32)*2,-Math.pow(2,32),-(Math.pow(2,32)+1),-Math.pow(2,40),]; for(var index of indices){ pattern.lastIndex=index;var result=pattern.exec(string); assert.sameValue(result.index,1);assert.sameValue(result.length,1); assert.sameValue(result[0],'mn');assert.sameValue(pattern.lastIndex,3); }"# = some false := by kernel_rfl
theorem one_capture : checked r#"var pattern=/mn/gi; var string='0MNz'; var indices=[ -Math.pow(2,32)*2,-Math.pow(2,32),-(Math.pow(2,32)+1),-Math.pow(2,40),]; for(var index of indices){ pattern.lastIndex=index;var result=pattern.exec(string); assert.sameValue(result.index,1);assert.sameValue(result.length,2); assert.sameValue(result[0],'MN');assert.sameValue(pattern.lastIndex,3); }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpNegativeIndex.Wrong.old_cursor
#print axioms JsProof.Test262.RegExpNegativeIndex.Wrong.original_subject
#print axioms JsProof.Test262.RegExpNegativeIndex.Wrong.one_capture

end JsProof.Test262.RegExpNegativeIndex.Wrong
