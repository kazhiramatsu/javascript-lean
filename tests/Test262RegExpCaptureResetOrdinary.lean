import Test262RegExpCaptureReset
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCaptureReset.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpCaptureReset.lexAll s | none
  let c ← RegExpCaptureReset.parse ts
  return RegExpCaptureReset.check c

theorem branch : checked r#"var rx=/(?:(c)|(d)){2}/; var testInput="xcd"; var output=rx.exec(testInput); assert.compareArray(output,["cd",undefined,"d"]); assert.sameValue(output.index,1); assert.sameValue(output.input,testInput);"# = some true := by kernel_rfl
theorem ahead : checked r#"var rx=/(\2(x)){3}/; var testInput="xxxx"; var output=rx.exec(testInput); assert.compareArray(output,["xxx","x","x"]); assert.sameValue(output.index,0); assert.sameValue(output.input,testInput);"# = some true := by kernel_rfl
theorem inner : checked r#"var rx=/(h\1)+/; var testInput="hh"; var output=rx.exec(testInput); assert.compareArray(output,["hh","h"]); assert.sameValue(output.index,0); assert.sameValue(output.input,testInput);"# = some true := by kernel_rfl
theorem skipped : checked r#"var rx=/(?:^(q)|\1(z)|w){2}/; var testInput="qz"; var output=rx.exec(testInput); assert.compareArray(output,["qz",undefined,"z"]); assert.sameValue(output.index,0); assert.sameValue(output.input,testInput);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpCaptureReset.Ordinary.branch
#print axioms JsProof.Test262.RegExpCaptureReset.Ordinary.ahead
#print axioms JsProof.Test262.RegExpCaptureReset.Ordinary.inner
#print axioms JsProof.Test262.RegExpCaptureReset.Ordinary.skipped

end JsProof.Test262.RegExpCaptureReset.Ordinary
