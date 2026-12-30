import Test262RegExpCaptureReset
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCaptureReset.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpCaptureReset.lexAll s | return false
  return (RegExpCaptureReset.parse ts).isSome

theorem excluded_bad_ref : admitted r#"var rx=/(a)\3/; var testInput="a"; var output=rx.exec(testInput); assert.compareArray(output,["a","a"]); assert.sameValue(output.index,0); assert.sameValue(output.input,testInput);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var rx=/(?:(c)|(d)){2}/; var assert="xcd"; var output=rx.exec(assert); assert.compareArray(output,["cd",undefined,"d"]); assert.sameValue(output.index,1); assert.sameValue(output.input,assert);"# = false := by kernel_rfl
theorem excluded_scope : admitted r#"var rx=/(?:(c)|(d)){2}/; var testInput="xcd"; var output=output.exec(testInput); assert.compareArray(output,["cd",undefined,"d"]); assert.sameValue(output.index,1); assert.sameValue(output.input,testInput);"# = false := by kernel_rfl
theorem excluded_different : admitted r#"var rx=/(?:(c)|(d)){2}/; var testInput="xcd"; var output=rx.exec(testInput); assert.compareArray(output,["cd",undefined,"d"]); assert.sameValue(output.index,1); assert.sameValue(output.input,rx);"# = false := by kernel_rfl
theorem excluded_bad_flag : admitted r#"var rx=/(?:(c)|(d)){2}/i; var testInput="xcd"; var output=rx.exec(testInput); assert.compareArray(output,["cd",undefined,"d"]); assert.sameValue(output.index,1); assert.sameValue(output.input,testInput);"# = false := by kernel_rfl
theorem excluded_hole : admitted r#"var rx=/(?:(c)|(d)){2}/; var testInput="xcd"; var output=rx.exec(testInput); assert.compareArray(output,["cd",,"d"]); assert.sameValue(output.index,1); assert.sameValue(output.input,testInput);"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"var rx=/(?:(c)|(d)){2}/; var testInput="xcd"; var rx=rx.exec(testInput); assert.compareArray(rx,["cd",undefined,"d"]); assert.sameValue(rx.index,1); assert.sameValue(rx.input,testInput);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var rx=/(?:(c)|(d)){2}/; var testInput="xcd"; var output=rx.exec(testInput); assert.compareArray(output,["cd",undefined,"d"]); assert.sameValue(output.index,1); assert.sameValue(output.input,testInput);other();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpCaptureReset.Boundary.excluded_bad_ref
#print axioms JsProof.Test262.RegExpCaptureReset.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCaptureReset.Boundary.excluded_scope
#print axioms JsProof.Test262.RegExpCaptureReset.Boundary.excluded_different
#print axioms JsProof.Test262.RegExpCaptureReset.Boundary.excluded_bad_flag
#print axioms JsProof.Test262.RegExpCaptureReset.Boundary.excluded_hole
#print axioms JsProof.Test262.RegExpCaptureReset.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpCaptureReset.Boundary.excluded_extra

end JsProof.Test262.RegExpCaptureReset.Boundary
