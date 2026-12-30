import Test262RegExpCaptureReset
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCaptureReset.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCaptureReset.lexAll s | none
  let c ← RegExpCaptureReset.parse ts
  return RegExpCaptureReset.check c

theorem stale : checked r#"var rx=/(?:(c)|(d)){2}/; var testInput="xcd"; var output=rx.exec(testInput); assert.compareArray(output,["cd","c","d"]); assert.sameValue(output.index,1); assert.sameValue(output.input,testInput);"# = some false := by kernel_rfl
theorem shift : checked r#"var rx=/(a\1){2}/; var testInput="xxaa"; var output=rx.exec(testInput); assert.compareArray(output,["aa","a"]); assert.sameValue(output.index,1); assert.sameValue(output.input,testInput);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCaptureReset.Wrong.stale
#print axioms JsProof.Test262.RegExpCaptureReset.Wrong.shift

end JsProof.Test262.RegExpCaptureReset.Wrong
